import Formal.Contract.Run

/-!
# Symbolic values and the state of a path

`flick-core/src/logic/contract/state`: what the checker of a contract knows on one path through
a body. An unknown `Int` is a variable of the linear facts, an unknown `Bool` or value of a data
type is a symbol. A `match` refines a symbol to a constructor with unknown fields.

Rust undoes the changes of a branch before it takes the next one (`mark`, `restore`). Here each
branch has a state of its own.
-/

namespace Flick.Contract

open Flick.Omega

inductive Formula where
  | tt
  | ff
  /-- An unknown `Bool`. -/
  | atom (id : Nat)
  /-- `f >= 0` -/
  | ge (f : Linear)
  /-- `f == 0` -/
  | eq (f : Linear)
  | not (a : Formula)
  | and (a b : Formula)
  | or (a b : Formula)
  deriving DecidableEq, Repr

namespace Formula

def mkNot : Formula → Formula
  | .tt => .ff
  | .ff => .tt
  | .not a => a
  | a => .not a

def mkAnd : Formula → Formula → Formula
  | .ff, _ | _, .ff => .ff
  | .tt, a | a, .tt => a
  | a, b => .and a b

def mkOr : Formula → Formula → Formula
  | .tt, _ | _, .tt => .tt
  | .ff, a | a, .ff => a
  | a, b => .or a b

/-- `a == b`, or `a != b` where `eq` is false. -/
def mkEq (eq : Bool) : Formula → Formula → Formula
  | .tt, a | a, .tt => if eq then a else mkNot a
  | .ff, a | a, .ff => if eq then mkNot a else a
  | a, b =>
    if eq then mkOr (mkAnd a b) (mkAnd (mkNot a) (mkNot b))
    else mkOr (mkAnd a (mkNot b)) (mkAnd (mkNot a) b)

end Formula

inductive Sym where
  | int (f : Linear)
  | bool (b : Bool)
  | expr (f : Formula)
  | unit
  | con (c : Ctor) (args : List Sym)
  /-- `helper` where a definition that a clause unfolds made the function. -/
  | clo (helper : Bool) (env : List (Name × Sym)) (x : Name) (body : Term)
  | fn (f : Name) (args : List Sym)
  /-- An unknown value of the type. -/
  | sym (id : Nat) (ty : Ty)

abbrev Env := List (Name × Sym)

structure State where
  path : Path := { vars := 0, facts := [] }
  syms : Nat := 0
  /-- The constructors the path has found for symbols, the last first. -/
  refined : List (Nat × Ctor × List Sym) := []

/-- What stands outside the domain (`FLICK-T082`). -/
inductive Refusal where
  | unbound
  /-- A literal or a pattern that is no `Int`. -/
  | literal
  | notInt
  | notBool
  | notUnit
  /-- A `match` or a comparison of constructors on a value the checker cannot look into. -/
  | opaque
  | arity
  /-- `+`, `-` or a negation in a definition that a clause unfolds. -/
  | helperArithmetic
  /-- A call of what is no known function. -/
  | unknownFunction
  /-- A function as an argument or as the result of a contract. -/
  | escapes
  /-- The contract of the function is not checked yet, so it cannot be assumed. -/
  | unverified (f : Name)
  | undefined (d : Def)
  /-- A type that is unknown or contains itself. -/
  | type
  deriving DecidableEq, Repr

/-- The part of a certificate that is missing or does not check (`FLICK-T083`). -/
inductive Obligation where
  /-- The range of a result of `+`, `-` or a negation. -/
  | range
  | lowerBound
  | upperBound
  /-- The range of an integer that a clause passes to a function with a contract. -/
  | argument
  /-- A condition that is false as written closes its path. -/
  | contradiction
  /-- Both branches: of an `if`, a `Bool` pattern, a pattern of `Int`s, and of an assumed `||`,
  `!(… && …)` or `!=`. -/
  | ifBranches
  | boolBranches
  | patternBranches
  | orBranches
  | andBranches
  | neBranches
  /-- One branch for each constructor, in order. -/
  | constructors
  | constructorCount (found expected : Nat)
  | constructorName (found expected : Name)
  /-- No value is left for the end of a `match`. -/
  | fallthrough
  | fallthroughLive
  | call
  | callee (found expected : Name)
  | preconditions
  | preconditionCount (found expected : Nat)
  | postconditions
  | postconditionCount (found expected : Nat)
  /-- A goal: true as written, a conjunction, one fact, `!=`, or on an impossible path. -/
  | tautology
  | conjunction
  | leaf
  | ne
  | fact
  | impossible
  deriving DecidableEq, Repr

inductive Failure where
  | refused (why : Refusal)
  | invalid (what : Obligation)
  /-- A number outside `i128`, or no fuel left (`FLICK-T084`). -/
  | exhausted
  /-- An argument or a result that does not have the type its contract says. Rust does not
  look: the type checker has. -/
  | mistyped
  deriving DecidableEq, Repr

/-- The paths from one point of the evaluation, in the order Rust takes them: each reaches the
next point or fails. A path the certificate closes is not there. -/
def Paths (α : Type) := List (Except Failure α)

namespace Paths

def fail {α : Type} (e : Failure) : Paths α := [.error e]
def refuse {α : Type} (why : Refusal) : Paths α := fail (.refused why)
def invalid {α : Type} (what : Obligation) : Paths α := fail (.invalid what)
/-- No path is left. -/
def closed {α : Type} : Paths α := []
def both {α : Type} (p q : Paths α) : Paths α := List.append p q

/-- The paths for each member of a list. -/
def each {α β : Type} (xs : List α) (f : α → Paths β) : Paths β := List.flatMap f xs

instance : Monad Paths where
  pure a := [.ok a]
  bind p k := p.flatMap fun
    | .ok a => k a
    | .error e => [.error e]

def of {α : Type} : Except Failure α → Paths α
  | .ok a => pure a
  | .error e => fail e

/-- The first failure, which is the one Rust reports. -/
def verdict {α : Type} : Paths α → Except Failure Unit
  | [] => .ok ()
  | .ok _ :: rest => verdict rest
  | .error e :: _ => .error e

end Paths

/-- A checked operation on numbers. -/
def checked {α : Type} : Option α → Except Failure α
  | some a => .ok a
  | none => .error .exhausted

namespace Formula

/-- A `Bool` as the checker writes it. -/
def toSym : Formula → Sym
  | .tt => .bool true
  | .ff => .bool false
  | f => .expr f

end Formula

/-- `a + b` and `a - b` as forms. -/
def plus (a b : Linear) : Option Linear := Linear.combine [(a, 1), (b, 1)]
def minus (a b : Linear) : Option Linear := do Linear.combine [(a, 1), (← b.neg, 1)]
/-- `f < 0`, as a fact. -/
def notGe (f : Linear) : Option Linear := do (← f.neg).addConst (-1)

/-- `op a b`; without a variable it is known. -/
def Cmp.form (op : Cmp) (a b : Linear) : Option Sym := do
  let ge (f : Linear) : Sym :=
    if f.coeffs = [] then .bool (decide (0 ≤ f.constant)) else .expr (.ge f)
  match op with
  | .eq =>
    let f ← minus a b
    some (if f.coeffs = [] then .bool (decide (f.constant = 0)) else .expr (.eq f))
  | .ne =>
    let f ← minus a b
    some (if f.coeffs = [] then .bool (decide (f.constant ≠ 0)) else .expr (.not (.eq f)))
  | .le => some (ge (← minus b a))
  | .lt => some (ge (← (← minus b a).addConst (-1)))
  | .ge => some (ge (← minus a b))
  | .gt => some (ge (← (← minus a b).addConst (-1)))

namespace State

def assume (st : State) (f : Linear) : State :=
  { st with path := { st.path with facts := st.path.facts ++ [f] } }

def setBool (st : State) (id : Nat) (b : Bool) : State :=
  { st with path := { st.path with bools := st.path.bools ++ [(id, b)] } }

def bool? (st : State) (id : Nat) : Option Bool :=
  (st.path.bools.reverse.find? fun b => b.1 == id).map (·.2)

def refine (st : State) (id : Nat) (c : Ctor) (args : List Sym) : State :=
  { st with refined := (id, c, args) :: st.refined }

/-- `v`, or the constructor the path has found for it. -/
def head (st : State) : Sym → Sym
  | .sym id ty =>
    match st.refined.lookup id with
    | some (c, args) => .con c args
    | none => .sym id ty
  | v => v

/-- Whether the certificate shows that the path is impossible. -/
def refuted (st : State) (maxIndex : Nat) : Leaf → Bool
  | .trivial => st.path.absurd
  | .omega proof => check maxIndex st.path.facts st.path.vars proof

mutual
/-- An unknown value of the type. -/
def fresh (st : State) : Ty → Except Failure (Sym × State)
  | .int =>
    let x := st.path.vars
    .ok (.int ⟨[(x, 1)], 0⟩,
      { st with path := { st.path with vars := x + 1, facts := st.path.facts ++ bounds x } })
  | .bool => .ok (.expr (.atom st.syms), { st with syms := st.syms + 1 })
  | .unit => .ok (.unit, st)
  | .tuple ts => do
    let (vs, st) ← freshAll st ts
    .ok (.con (.tuple ts.length) vs, st)
  | .data d args => .ok (.sym st.syms (.data d args), { st with syms := st.syms + 1 })
  | .rigid a => .ok (.sym st.syms (.rigid a), { st with syms := st.syms + 1 })
  | .fn a b => .ok (.sym st.syms (.fn a b), { st with syms := st.syms + 1 })
  | .refused => .error (.refused .type)
def freshAll (st : State) : List Ty → Except Failure (List Sym × State)
  | [] => .ok ([], st)
  | t :: ts => do
    let (v, st) ← fresh st t
    let (vs, st) ← freshAll st ts
    .ok (v :: vs, st)
end

def int (st : State) (v : Sym) : Except Failure Linear :=
  match st.head v with
  | .int f => .ok f
  | _ => .error (.refused .notInt)

def formula (st : State) (v : Sym) : Except Failure Formula :=
  match st.head v with
  | .bool true => .ok .tt
  | .bool false => .ok .ff
  | .expr f => .ok f
  | .sym id .bool => .ok (.atom id)
  | _ => .error (.refused .notBool)

end State

mutual
/-- Whether the value is or contains a function. -/
def Sym.escapes : Sym → Bool
  | .clo .. | .fn .. => true
  | .con _ args => Sym.escapesAny args
  | _ => false
def Sym.escapesAny : List Sym → Bool
  | [] => false
  | v :: vs => v.escapes || Sym.escapesAny vs
end

mutual
/-- The integers of the value, in order. Those of a symbol are `Int`s by its type. -/
def Sym.ints : Sym → List Linear
  | .int f => [f]
  | .con _ args => Sym.intsOf args
  | _ => []
def Sym.intsOf : List Sym → List Linear
  | [] => []
  | v :: vs => v.ints ++ Sym.intsOf vs
end

mutual
/-- Whether a value of the first type is one of the second. -/
def Ty.le : Ty → Ty → Bool
  | _, .rigid _ | _, .fn _ _ | _, .refused => true
  | .int, .int | .bool, .bool | .unit, .unit => true
  | .tuple ts, .tuple us => Ty.les ts us
  | .data d ts, .data e us => d == e && Ty.les ts us
  | _, _ => false
def Ty.les : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => t.le u && Ty.les ts us
  | _, _ => false
end

mutual
/-- Whether the value has the shape of the type. -/
def Sym.fits (data : Name → Option Decl) : Sym → Ty → Bool
  | _, .rigid _ | _, .fn _ _ | _, .refused => true
  | .int _, .int | .bool _, .bool | .expr _, .bool | .unit, .unit => true
  | .con c vs, .tuple ts => c == .tuple ts.length && Sym.fitAll data vs ts
  | .con (.data e k n) vs, .data d args =>
    match data d with
    | none => false
    | some decl =>
      match decl.ctors.lookup k with
      | none => false
      | some ts => e == d && n == ts.length && Sym.fitAll data vs (Ty.insts decl.params args ts)
  | .sym _ t, ty => t.le ty
  | _, _ => false
def Sym.fitAll (data : Name → Option Decl) : List Sym → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.fits data t && Sym.fitAll data vs ts
  | _, _ => false
end

/-! ## Patterns -/

/-- What a pattern needs to know first. -/
inductive Split where
  | data (id : Nat) (ty : Name) (args : List Ty)
  | tuple (id : Nat) (args : List Ty)
  | bool (id : Nat)

inductive Match where
  /-- It takes the value where every condition is true. -/
  | yes (names : Env) (conds : List Formula)
  | no
  | split (on : Split)

mutual
def Pat.symRun (st : State) : Pat → Sym → Except Failure Match
  | .wild, _ => .ok (.yes [] [])
  | .bind x, v => .ok (.yes [(x, st.head v)] [])
  | .unit, v => match st.head v with
    | .unit => .ok (.yes [] [])
    | _ => .error (.refused .notUnit)
  | .int k, v =>
    if -2147483648 ≤ k ∧ k ≤ 2147483647 then
      match st.head v with
      | .int f => do
        let f ← checked (f.addConst (-k))
        .ok (if f.coeffs = [] then (if f.constant = 0 then .yes [] [] else .no)
          else .yes [] [.eq f])
      | _ => .error (.refused .notInt)
    else .error (.refused .literal)
  | .bool b, v =>
    let known (c : Bool) : Except Failure Match := .ok (if c = b then .yes [] [] else .no)
    let atom (id : Nat) : Except Failure Match :=
      match st.bool? id with
      | some c => known c
      | none => .ok (.split (.bool id))
    match st.head v with
    | .bool c => known c
    | .expr .tt => known true
    | .expr .ff => known false
    | .expr (.atom id) => atom id
    | .sym id .bool => atom id
    | .expr f => .ok (.yes [] [if b then f else f.mkNot])
    | _ => .error (.refused .notBool)
  | .con c ps, v => match st.head v with
    | .con d vs =>
      if vs.length = d.arity then
        if d = c then
          if ps.length = vs.length then Pat.symRuns st ps vs else .error (.refused .arity)
        else .ok .no
      else .error (.refused .opaque)
    | .sym id (.data d args) => .ok (.split (.data id d args))
    | .sym id (.tuple args) => .ok (.split (.tuple id args))
    | _ => .error (.refused .opaque)
def Pat.symRuns (st : State) : List Pat → List Sym → Except Failure Match
  | [], [] => .ok (.yes [] [])
  | p :: ps, v :: vs => do
    match ← p.symRun st v with
    | .no => .ok .no
    | .split on => .ok (.split on)
    | .yes xs cs =>
      match ← Pat.symRuns st ps vs with
      | .no => .ok .no
      | .split on => .ok (.split on)
      | .yes ys ds => .ok (.yes (xs ++ ys) (cs ++ ds))
  | _, _ => .error (.refused .arity)
end

/-- The conjunction of the conditions, if there is one. -/
def conj : List Formula → Option Formula
  | [] => none
  | c :: cs => some (cs.foldl Formula.mkAnd c)

end Flick.Contract
