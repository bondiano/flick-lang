import Formal.TypeIndex.Reduce.Step

namespace Flick.TypeIndex

/-! ## Semantic Domain (`Val`, `ThunkVal`, `Neutral`) and Quotation -/

mutual
  /-- Weak-head semantic values of the higher-order index evaluator. -/
  inductive Val where
    | lam (hint : String) (dom : IndexKind) (body : Term) (env : List ThunkVal)
    | ctor (c : Ctor) (args : List ThunkVal)
    | partialCall (name : String) (args : List ThunkVal)
    | partialPrim (op : PrimOp) (args : List ThunkVal)
    | sym (s : List Char)
    | chr (c : Char)
    | int (n : Int)
    | recClosed (fields : List (String × ThunkVal))
    | neu (n : Neutral)

  /-- Lazy unevaluated argument or `let` suspension, or an already-forced value. -/
  inductive ThunkVal where
    | delayed (expr : Term) (env : List ThunkVal)
    | ready (val : Val)

  /-- Suspended neutral spines blocked on abstract variables or waiting calls. -/
  inductive Neutral where
    | var (i : Nat)
    | app (fn : Neutral) (arg : ThunkVal)
    | callWait (name : String) (args : List ThunkVal)
    | primWait (op : PrimOp) (args : List ThunkVal)
    | ifWait (cond : Neutral) (yes : ThunkVal) (no : ThunkVal)
    | matchWait (scrut : Val) (arms : List (Pat × Term)) (env : List ThunkVal)
end

mutual
  /-- Quotes a semantic value back to a de Bruijn `Term`. -/
  def quoteVal : Val → Term
    | .lam hint dom body env =>
      .lam hint dom (body.subst (liftSubst 1 (envSubst (quoteThunkList env))))
    | .ctor c args => .ctor c (quoteThunkList args)
    | .partialCall name args => .call name (quoteThunkList args)
    | .partialPrim op args => .prim op (quoteThunkList args)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n
    | .recClosed fs => .recClosed (quoteThunkFields fs)
    | .neu n => quoteNeutral n

  /-- Quotes a lazy thunk or forced value back to a `Term`. -/
  def quoteThunk : ThunkVal → Term
    | .delayed expr env => expr.subst (envSubst (quoteThunkList env))
    | .ready v => quoteVal v

  /-- Quotes a suspended neutral spine back to a neutral `Term`. -/
  def quoteNeutral : Neutral → Term
    | .var i => .var i
    | .app fn arg => .app (quoteNeutral fn) (quoteThunk arg)
    | .callWait name args => .call name (quoteThunkList args)
    | .primWait op args => .prim op (quoteThunkList args)
    | .ifWait c y n => .if_ (quoteNeutral c) (quoteThunk y) (quoteThunk n)
    | .matchWait s arms env =>
      .match_ (quoteVal s) (substArms (envSubst (quoteThunkList env)) arms)

  def quoteThunkList : List ThunkVal → List Term
    | [] => []
    | th :: ths => quoteThunk th :: quoteThunkList ths

  def quoteThunkFields : List (String × ThunkVal) → List (String × Term)
    | [] => []
    | (l, th) :: rest => (l, quoteThunk th) :: quoteThunkFields rest
end

abbrev quote : Val → Term := quoteVal

@[simp] theorem quoteThunkList_length (ths : List ThunkVal) :
    (quoteThunkList ths).length = ths.length := by
  induction ths with
  | nil => rfl
  | cons _ _ ih => simp [quoteThunkList, ih]

theorem quoteThunkList_append (xs ys : List ThunkVal) :
    quoteThunkList (xs ++ ys) = quoteThunkList xs ++ quoteThunkList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [quoteThunkList, ih]

theorem quoteThunkList_reverse (xs : List ThunkVal) :
    quoteThunkList xs.reverse = (quoteThunkList xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [quoteThunkList, quoteThunkList_append, ih]

/-- Suspends a list of expressions lazily in `env`. -/
def suspendList (env : List ThunkVal) : List Term → List ThunkVal
  | [] => []
  | t :: ts => .delayed t env :: suspendList env ts

/-- Suspends record field expressions lazily in `env`. -/
def suspendFields (env : List ThunkVal) : List (String × Term) → List (String × ThunkVal)
  | [] => []
  | (l, t) :: rest => (l, .delayed t env) :: suspendFields env rest

@[simp] theorem suspendList_length (env : List ThunkVal) (ts : List Term) :
    (suspendList env ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [suspendList, ih]

@[simp] theorem quoteThunkList_suspend (env : List ThunkVal) (ts : List Term) :
    quoteThunkList (suspendList env ts) = substList (envSubst (quoteThunkList env)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [suspendList, quoteThunkList, quoteThunk, substList, ih]

@[simp] theorem quoteThunkFields_suspend (env : List ThunkVal) (fs : List (String × Term)) :
    quoteThunkFields (suspendFields env fs) = substFields (envSubst (quoteThunkList env)) fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨l, t⟩ := f
    simp [suspendFields, quoteThunkFields, quoteThunk, substFields, ih]

theorem quoteThunkList_getElem? (ths : List ThunkVal) :
    ∀ i : Nat, (quoteThunkList ths)[i]? = (ths[i]?).map quoteThunk := by
  intro i
  induction ths generalizing i with
  | nil => rfl
  | cons th rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

/-- Syntactic neutrality of quoted neutral spines. -/
inductive IsNeutral : Term → Prop where
  | var (i : Nat) : IsNeutral (.var i)
  | app {fn arg} : IsNeutral fn → IsNeutral (.app fn arg)
  | call (name : String) (args : List Term) : IsNeutral (.call name args)
  | prim (op : PrimOp) (args : List Term) : IsNeutral (.prim op args)
  | if_ {c y n} : IsNeutral c → IsNeutral (.if_ c y n)
  | match_ (s : Term) (arms : List (Pat × Term)) : IsNeutral (.match_ s arms)

/-- **Neutral quotation (`quoteNeutral_isNeutral`)**: quoting any `Neutral` spine
produces a syntactically neutral `Term` (`IsNeutral`). -/
theorem quoteNeutral_isNeutral : ∀ n : Neutral, IsNeutral (quoteNeutral n)
  | .var i => .var i
  | .app fn _ => .app (quoteNeutral_isNeutral fn)
  | .callWait name args => .call name (quoteThunkList args)
  | .primWait op args => .prim op (quoteThunkList args)
  | .ifWait c _ _ => .if_ (quoteNeutral_isNeutral c)
  | .matchWait s arms env => .match_ (quoteVal s) (substArms (envSubst (quoteThunkList env)) arms)

theorem IsNeutral.isNeutralHead_true {t : Term} (h : IsNeutral t) :
    isNeutralHead t = true := by
  cases h <;> rfl


end Flick.TypeIndex
