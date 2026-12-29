import Formal.Contract.Run

/-!
# The code of a definition, without the names it binds

A comparison of two revisions calls a function unchanged when its definition is the same in both
up to where it stands and the names of what it binds, and everything it reaches is
(`docs/formal/revision-comparison.md` §2, `canonical_body` of `flick-core/src/ir/identity`).
Here `Term.canon` takes the names out: a name becomes its distance from the innermost binder.

A contract is not part of what a function computes, so `Program.code?` gives a function with a
contract and a definition without one the same form.
-/

namespace Flick.Contract

/-- How many names stand between `x` and where it is bound. A name that nothing binds stays
apart from every one that is bound, and from every other. -/
def Name.index (x : Name) : List Name → Name
  | [] => x
  | y :: ys => if x = y then 0 else Name.index x ys + 1

mutual
def Pat.canon : Pat → Pat
  | .bind _ => .bind 0
  | .con c ps => .con c (Pat.canons ps)
  | p => p
def Pat.canons : List Pat → List Pat
  | [] => []
  | p :: ps => p.canon :: Pat.canons ps
end

mutual
/-- The names a pattern binds, from the left. -/
def Pat.names : Pat → List Name
  | .bind x => [x]
  | .con _ ps => Pat.namesAll ps
  | _ => []
def Pat.namesAll : List Pat → List Name
  | [] => []
  | p :: ps => p.names ++ Pat.namesAll ps
end

mutual
/-- The term with a number for each name that `scope` binds, the innermost first. -/
def Term.canon (scope : List Name) : Term → Term
  | .var x => .var (x.index scope)
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .add a b => .add (a.canon scope) (b.canon scope)
  | .sub a b => .sub (a.canon scope) (b.canon scope)
  | .neg a => .neg (a.canon scope)
  | .cmp op a b => .cmp op (a.canon scope) (b.canon scope)
  | .boolEq e a b => .boolEq e (a.canon scope) (b.canon scope)
  | .tagEq e a b => .tagEq e (a.canon scope) (b.canon scope)
  | .and a b => .and (a.canon scope) (b.canon scope)
  | .or a b => .or (a.canon scope) (b.canon scope)
  | .not a => .not (a.canon scope)
  | .ite c t e => .ite (c.canon scope) (t.canon scope) (e.canon scope)
  | .lam x t => .lam 0 (t.canon (x :: scope))
  | .app f a first => .app (f.canon scope) (a.canon scope) first
  | .con c => .con c
  | .case s arms => .case (s.canon scope) (Term.canonArms scope arms)
  | .bind x s t => .bind 0 (s.canon scope) (t.canon (x :: scope))
  | .ref d => .ref d
def Term.canonArms (scope : List Name) : List (Pat × Term) → List (Pat × Term)
  | [] => []
  | (p, t) :: rest => (p.canon, t.canon (p.names.reverse ++ scope)) :: Term.canonArms scope rest
end

mutual
/-- The definitions a term names. -/
def Term.refs : Term → List Def
  | .var _ | .int _ | .bool _ | .unit | .con _ => []
  | .neg a | .not a | .lam _ a => a.refs
  | .add a b | .sub a b | .cmp _ a b | .boolEq _ a b | .tagEq _ a b | .and a b | .or a b
  | .app a b _ | .bind _ a b => a.refs ++ b.refs
  | .ite c t e => c.refs ++ t.refs ++ e.refs
  | .case s arms => s.refs ++ Term.refsArms arms
  | .ref d => [d]
def Term.refsArms : List (Pat × Term) → List Def
  | [] => []
  | (_, t) :: rest => t.refs ++ Term.refsArms rest
end

/-- The function of these parameters. -/
def lams (xs : List Name) (body : Term) : Term := xs.foldr .lam body

/-- What a name stands for, with a contract or without. -/
def Program.code? (P : Program) : Def → Option Term
  | .value f =>
    match P.fn? f with
    | some g => some (lams (g.params.map (·.1)) g.body)
    | none => P.def? (.value f)
  | .method f => P.def? (.method f)

end Flick.Contract
