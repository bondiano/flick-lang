import Formal.Omega.Range

/-!
# The language of function contracts (`docs/formal/proofs.md`)

The terms that `flick-core/src/logic/contract/term` extracts from a checked function: of its
body, of the clauses of its contract, and of the definitions they unfold. A name is a number
here: the names a program uses are finitely many, and nothing but their equality counts. A type
or a definition is known by its module and name together.

Tuples and `Unit` are types of their own; in Rust they are data types of a reserved module.
A type applied through the parameter of a class has no form: no contract admits one.
-/

namespace Flick.Contract

abbrev Name := Nat

inductive Ty where
  | int
  | bool
  | unit
  | tuple (args : List Ty)
  | data (ty : Name) (args : List Ty)
  /-- A type parameter. -/
  | rigid (a : Name)
  | fn (a b : Ty)
  /-- A type outside the domain. -/
  | refused
  deriving Repr

inductive Ctor where
  | tuple (arity : Nat)
  | data (ty name : Name) (arity : Nat)
  deriving DecidableEq, Repr

def Ctor.arity : Ctor → Nat
  | .tuple n | .data _ _ n => n

/-- The declaration of a data type: its parameters, its constructors with their fields. -/
structure Decl where
  params : List Name
  ctors : List (Name × List Ty)
  recursive : Bool := false
  deriving Repr

inductive Pat where
  | wild
  | bind (x : Name)
  | int (k : Int)
  | bool (b : Bool)
  | unit
  | con (c : Ctor) (args : List Pat)
  deriving Repr

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- What a term unfolds: a definition, or a method of a known instance. -/
inductive Def where
  | value (f : Name)
  | method (f : Name)
  /-- A method of `Numeric Int`: `+` as a term names it. -/
  | operator (f : Name)
  deriving DecidableEq, Repr

inductive Term where
  | var (x : Name)
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | add (a b : Term)
  | sub (a b : Term)
  | neg (a : Term)
  | cmp (op : Cmp) (a b : Term)
  /-- `==` of `Bool`, or `!=` where `eq` is false. -/
  | boolEq (eq : Bool) (a b : Term)
  /-- `==` of a type whose constructors have no fields, by constructor. -/
  | tagEq (eq : Bool) (a b : Term)
  | and (a b : Term)
  | or (a b : Term)
  | not (a : Term)
  | ite (c t e : Term)
  | lam (x : Name) (body : Term)
  /-- `argFirst` where the source evaluates the argument first, as `x |> f` does. -/
  | app (f a : Term) (argFirst : Bool)
  | con (c : Ctor)
  | case (scrut : Term) (arms : List (Pat × Term))
  | bind (x : Name) (value body : Term)
  | ref (d : Def)
  deriving Repr

/-- What a caller knows of a function: never its body. -/
structure Spec where
  params : List (Name × Ty)
  result : Ty
  requires : List Term
  ensures : List Term
  deriving Repr

structure Fn extends Spec where
  body : Term
  deriving Repr

/-- A project: its data types, the definitions without a contract, the functions with one. -/
structure Program where
  data : List (Name × Decl) := []
  defs : List (Def × Term) := []
  fns : List (Name × Fn) := []

def Program.decl? (P : Program) (d : Name) : Option Decl := P.data.lookup d
def Program.def? (P : Program) (d : Def) : Option Term := P.defs.lookup d
def Program.fn? (P : Program) (f : Name) : Option Fn := P.fns.lookup f

/-- The names bound to the values, a later one in front of an earlier. -/
def bindAll {α : Type} (names : List Name) (values : List α) (env : List (Name × α)) :
    List (Name × α) :=
  (names.zip values).reverse ++ env

/-- The argument of parameter `a`, or `a` itself. -/
def argOf (a : Name) : List Name → List Ty → Ty
  | p :: ps, t :: ts => if p = a then t else argOf a ps ts
  | _, _ => .rigid a

mutual
/-- `ty` with the parameters of its declaration given their arguments. -/
def Ty.inst (params : List Name) (args : List Ty) : Ty → Ty
  | .rigid a => argOf a params args
  | .tuple ts => .tuple (Ty.insts params args ts)
  | .data d ts => .data d (Ty.insts params args ts)
  | .fn a b => .fn (a.inst params args) (b.inst params args)
  | ty => ty
def Ty.insts (params : List Name) (args : List Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => t.inst params args :: Ty.insts params args ts
end

end Flick.Contract
