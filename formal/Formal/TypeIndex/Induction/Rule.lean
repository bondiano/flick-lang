import Formal.TypeIndex.Cert
import Formal.TypeIndex.Induction.Scoped

/-!
# Explicit induction over a static index: evidence and its check

An index lemma states that two index terms are equal for every value of its
parameters. A parameter ranges over naturals, over lists or over any term
(`Dom`). Its proof is a finite tree (`Proof`) whose leaves are conversions, each
with the trace of both reductions. `checkLemmas` checks the lemmas of an
`Evidence` in order: one may use only those before it.

The rule of induction (`Proof.ind`) eliminates one parameter. A branch reuses the
slot of the parameter for its recursive field, so the induction hypothesis is
the goal itself, read at that slot, and holds for nothing else. Nothing here
adds an equation to `normTraced`: outside a proof the two sides of a lemma stay
as different as they were.
-/

namespace Flick.TypeIndex

/-- What a parameter of an index lemma ranges over. -/
inductive Dom where
  /-- The naturals `Zero`, `Succ n`. -/
  | nat
  /-- Lists of any terms: `Nil`, `Cons x xs`. -/
  | list (elem : IndexKind)
  /-- Any term. No induction, and no use where a natural or a list is asked for. -/
  | any
  deriving DecidableEq, Repr

/-- A statement: the two sides are equal at every instance of the parameters. -/
structure Statement where
  params : List Dom
  left : Term
  right : Term
  deriving DecidableEq, Repr

/-- Whether a statement names only its own parameters. -/
def Statement.scoped (s : Statement) : Bool :=
  s.left.scoped s.params.length && s.right.scoped s.params.length

mutual
  inductive Proof where
    /-- The sides convert: their reductions, step by step. -/
    | conv (left right : List TraceStep)
    | symm (p : Proof)
    /-- `p` proves `left = mid`, `q` proves `mid = right`. -/
    | trans (mid : Term) (p q : Proof)
    /-- `p` proves `a = b`, and the sides are `context` with `a` and with `b` in
    its hole, the variable `0`. -/
    | cong (context a b : Term) (p : Proof)
    /-- The induction hypothesis, at the index it is used at. -/
    | hyp (index : Term)
    /-- An earlier lemma at `args`. -/
    | use (lemma_ : Nat) (args : List Term)
    /-- Induction on the parameter `x`, one branch for each constructor. -/
    | ind (x : Nat) (branches : Branches)
    deriving Repr

  inductive Branches where
    | nil
    | cons (tag : CtorTag) (p : Proof) (rest : Branches)
    deriving Repr
end

/-- `x := t` and every other variable itself. -/
def single (x : Nat) (t : Term) (i : Nat) : Term :=
  if i = x then t else .var i

/-- One branch of an elimination: its constructor, the value it gives the
parameter, the parameters it adds and whether its field is recursive. -/
structure Case where
  tag : CtorTag
  value : Term
  added : List Dom
  recursive : Bool

/-- The branches of an elimination of the parameter `x` among `n`: the
recursive field takes the slot of `x`, the head of a list a new one. -/
def Dom.cases (x n : Nat) : Dom → List Case
  | .nat =>
    [ ⟨.zero, .ctor .zero [], [], false⟩
    , ⟨.succ, .ctor .succ [.var x], [], true⟩ ]
  | .list k =>
    [ ⟨.nil, .ctor (.nil k) [], [], false⟩
    , ⟨.cons, .ctor (.cons k) [.var n, .var x], [.any], true⟩ ]
  | .any => []

/-- The hypothesis of a branch: its goal, at the variable that is the
recursive field. -/
structure Hyp where
  pred : Nat
  left : Term
  right : Term

/-- Whether a normal form is a value of `d`: built of constructors and of
parameters that are values of `d` themselves. A call that waits is none: it may
have no value at all. -/
def isValue (ctx : List Dom) (d : Dom) : Term → Bool
  | .var i => d == .any || ctx[i]? == some d
  | .ctor .zero [] => d == .any || d == .nat
  | .ctor .succ [n] => d == .any || (d == .nat && isValue ctx .nat n)
  | .ctor (.nil k) [] => d == .any || d == .list k
  | .ctor (.cons k) [_, t] => d == .any || (d == .list k && isValue ctx (.list k) t)
  | _ => d == .any

/-- The arguments of a lemma in normal form, each a value of its parameter. -/
def argValues (E : Env) (fuel : Nat) (ctx : List Dom) :
    List Dom → List Term → Verdict × List Term
  | [], [] => (.proved, [])
  | d :: ds, t :: ts =>
    match normTraced E fuel t with
    | .domainErr => (.outsideDomain, [])
    | .budgetErr => (.budgetExhausted, [])
    | .ok nf _ =>
      if isValue ctx d nf then
        match argValues E fuel ctx ds ts with
        | (.proved, nfs) => (.proved, nf :: nfs)
        | stop => stop
      else (.unproved, [])
  | _, _ => (.invalidCertificate, [])

/-- The equations of the evidence and the lemmas checked before. -/
structure Known where
  env : Env
  fuel : Nat
  equations : List CertEq
  lemmas : List Statement

/-- The definitions the evidence names, and no other. -/
def Known.defs (K : Known) : Env :=
  { kinds := K.env.kinds, ctors := K.env.ctors, equations := K.equations.map (·.eq) }

mutual
  /-- Whether `p` proves `left = right` under `ctx`. -/
  def checkProof (K : Known) (ctx : List Dom) (hyp : Option Hyp) (left right : Term) :
      Proof → Verdict
    | .conv trL trR => checkConv K.env K.fuel
        { lhs := left, rhs := right, equations := K.equations, lhsTrace := trL, rhsTrace := trR }
    | .symm p => checkProof K ctx hyp right left p
    | .trans mid p q =>
      match checkProof K ctx hyp left mid p with
      | .proved => checkProof K ctx hyp mid right q
      | stop => stop
    | .cong context a b p =>
      if termEq left (substOne a context) && termEq right (substOne b context) then
        checkProof K ctx hyp a b p
      else .invalidCertificate
    | .hyp index =>
      match hyp with
      | some h =>
        if termEq index (.var h.pred) && termEq left h.left && termEq right h.right then .proved
        else .invalidCertificate
      | none => .invalidCertificate
    | .use i args =>
      match K.lemmas[i]? with
      | some s =>
        if termEq left (s.left.subst (envSubst args)) &&
            termEq right (s.right.subst (envSubst args)) then
          (argValues K.defs K.fuel ctx s.params args).1
        else .invalidCertificate
      | none => .invalidCertificate
    | .ind x branches =>
      match ctx[x]? with
      | some d =>
        if d != .any && left.scoped ctx.length && right.scoped ctx.length then
          checkBranches K ctx x left right (d.cases x ctx.length) branches
        else .invalidCertificate
      | none => .invalidCertificate

  /-- One branch for each constructor, in their order. -/
  def checkBranches (K : Known) (ctx : List Dom) (x : Nat) (left right : Term) :
      List Case → Branches → Verdict
    | [], .nil => .proved
    | c :: cs, .cons tag p rest =>
      if c.tag == tag then
        match checkProof K (ctx ++ c.added)
            (if c.recursive then some ⟨x, left, right⟩ else none)
            (left.subst (single x c.value)) (right.subst (single x c.value)) p with
        | .proved => checkBranches K ctx x left right cs rest
        | stop => stop
      else .invalidCertificate
    | _, _ => .invalidCertificate
end

/-- An index lemma with its proof. -/
structure IndexLemma where
  statement : Statement
  proof : Proof

/-- Exported evidence: the definitions it reduces, by digest, and its lemmas. -/
structure Evidence where
  equations : List CertEq
  lemmas : List IndexLemma

/-- Checks `lemmas` in order after the statements `before`. -/
def checkLemmas (E : Env) (fuel : Nat) (eqs : List CertEq) :
    List Statement → List IndexLemma → Verdict
  | _, [] => .proved
  | before, l :: rest =>
    if l.statement.scoped then
      match checkProof ⟨E, fuel, eqs, before⟩ l.statement.params none l.statement.left
          l.statement.right l.proof with
      | .proved => checkLemmas E fuel eqs (before ++ [l.statement]) rest
      | stop => stop
    else .invalidCertificate

/-- Replays `evidence` in `E` for a goal the reader states: its last lemma has to
state that goal, and every definition has to be the one of `E`. -/
def replay (E : Env) (fuel : Nat) (evidence : Evidence) (goal : Statement) : Verdict :=
  if checkCertEqs E evidence.equations &&
      (evidence.lemmas.getLast?.map (·.statement)) == some goal then
    checkLemmas E fuel evidence.equations [] evidence.lemmas
  else .invalidCertificate

end Flick.TypeIndex
