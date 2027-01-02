import Formal.Contract.Term

/-!
# What a contract means

One relation gives the terms of a contract their value, `Run`. It has three ways to do
arithmetic (`Arith`): a program wraps to signed 32 bits, a clause computes over the integers,
and a clause read as an expression whose every result must be an `Int` has no value where one is
not. A definition a clause names is a function of the program, so it wraps, and so does a method
of an instance. Only an operator of `Int` is read as the clause is, for it is the clause's own
arithmetic.

What a term only names may compute in another way too (`Rules`, `RunWith`). The checker is right
about each of `Rules.Sound`, so an accepted certificate says more than `Run` does: see
`Formal/Contract/Strict.lean`.

`Meets` is the meaning of a contract: for all arguments of the parameters' types at which each
`require` is true, the body has a value, of the result type, and each `ensure` is true of it.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

inductive Arith where
  | wraps
  | exact
  | ranged
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  /-- A constructor with the arguments it has so far. -/
  | con (c : Ctor) (args : List Val)
  | clo (a : Arith) (env : List (Name × Val)) (x : Name) (body : Term)
  /-- A function with a contract, with the arguments it has so far. -/
  | fn (f : Name) (args : List Val)

abbrev ValEnv := List (Name × Val)

def Arith.result (a : Arith) (n : Int) : Option Int :=
  match a with
  | .wraps => some (wrap 32 true n)
  | .exact => some n
  | .ranged => if -2147483648 ≤ n ∧ n ≤ 2147483647 then some n else none

/-- In what arithmetic a run computes what a term only names. -/
structure Rules where
  /-- The body of a function with a contract. -/
  code : Arith
  /-- A definition without one, named where the arithmetic is this. -/
  under : Arith → Arith

/-- A program wraps, whoever names it. -/
@[reducible] def Rules.program : Rules := ⟨.wraps, fun _ => .wraps⟩

/-- The arithmetic of a body: it has each result that is an `Int`. -/
def Arith.codes : Arith → Bool
  | .wraps | .ranged => true
  | .exact => false

/-- The rules the checker is right about: a body has each result that is an `Int`, and so has a
definition that it names. One that a clause names may compute in any way, for the checker lets it
do no arithmetic. -/
structure Rules.Sound (ρ : Rules) : Prop where
  code : ρ.code.codes
  under : ∀ a, a.codes → (ρ.under a).codes

theorem Rules.program_sound : Rules.program.Sound := ⟨rfl, fun _ _ => rfl⟩

def Cmp.eval (op : Cmp) (m n : Int) : Bool :=
  match op with
  | .eq => decide (m = n)
  | .ne => decide (m ≠ n)
  | .lt => decide (m < n)
  | .le => decide (m ≤ n)
  | .gt => decide (n < m)
  | .ge => decide (n ≤ m)

mutual
/-- `some (some names)` where the pattern takes the value, `some none` where it does not. -/
def Pat.run : Pat → Val → Option (Option ValEnv)
  | .wild, _ => some (some [])
  | .bind x, v => some (some [(x, v)])
  | .int k, .int n => some (if n = k then some [] else none)
  | .bool b, .bool c => some (if c = b then some [] else none)
  | .unit, .unit => some (some [])
  | .con c ps, .con d vs => if d = c then Pat.runs ps vs else some none
  | _, _ => none
def Pat.runs : List Pat → List Val → Option (Option ValEnv)
  | [], [] => some (some [])
  | p :: ps, v :: vs =>
    match p.run v with
    | none => none
    | some none => some none
    | some (some bs) =>
      match Pat.runs ps vs with
      | none => none
      | some none => some none
      | some (some cs) => some (some (bs ++ cs))
  | _, _ => none
end

/-- The names a pattern binds, a later one in front. -/
def extend {α : Type} (names env : List (Name × α)) : List (Name × α) := names.reverse ++ env

/-- What has a value: a term, a function at an argument, the arms of a `match`. -/
inductive Job where
  | term (a : Arith) (env : ValEnv) (t : Term)
  | apply (f arg : Val)
  | arms (a : Arith) (env : ValEnv) (v : Val) (arms : List (Pat × Term))

inductive RunWith (ρ : Rules) (P : Program) : Job → Val → Prop where
  | var {env : ValEnv} : env.lookup x = some v → RunWith ρ P (.term a env (.var x)) v
  | int {env : ValEnv} : RunWith ρ P (.term a env (.int n)) (.int n)
  | bool {env : ValEnv} : RunWith ρ P (.term a env (.bool b)) (.bool b)
  | unit {env : ValEnv} : RunWith ρ P (.term a env .unit) .unit
  | con {env : ValEnv} : RunWith ρ P (.term a env (.con c)) (.con c [])
  | lam {env : ValEnv} : RunWith ρ P (.term a env (.lam x t)) (.clo a env x t)
  | add {env : ValEnv} :
      RunWith ρ P (.term a env s) (.int m) → RunWith ρ P (.term a env t) (.int n) →
      a.result (m + n) = some r → RunWith ρ P (.term a env (.add s t)) (.int r)
  | sub {env : ValEnv} :
      RunWith ρ P (.term a env s) (.int m) → RunWith ρ P (.term a env t) (.int n) →
      a.result (m - n) = some r → RunWith ρ P (.term a env (.sub s t)) (.int r)
  | neg {env : ValEnv} : RunWith ρ P (.term a env s) (.int m) → a.result (-m) = some r →
      RunWith ρ P (.term a env (.neg s)) (.int r)
  | cmp {env : ValEnv} {op : Cmp} :
      RunWith ρ P (.term a env s) (.int m) → RunWith ρ P (.term a env t) (.int n) →
      RunWith ρ P (.term a env (.cmp op s t)) (.bool (op.eval m n))
  | boolEq {env : ValEnv} :
      RunWith ρ P (.term a env s) (.bool b) → RunWith ρ P (.term a env t) (.bool c) →
      RunWith ρ P (.term a env (.boolEq e s t)) (.bool ((b == c) == e))
  | tagEq {env : ValEnv} {us vs : List Val} :
      RunWith ρ P (.term a env s) (.con c us) → RunWith ρ P (.term a env t) (.con d vs) →
      RunWith ρ P (.term a env (.tagEq e s t)) (.bool ((c == d) == e))
  | not {env : ValEnv} : RunWith ρ P (.term a env s) (.bool b) →
      RunWith ρ P (.term a env (.not s)) (.bool (!b))
  | and {env : ValEnv} :
      RunWith ρ P (.term a env (.ite s t (.bool false))) v → RunWith ρ P (.term a env (.and s t)) v
  | or {env : ValEnv} :
      RunWith ρ P (.term a env (.ite s (.bool true) t)) v → RunWith ρ P (.term a env (.or s t)) v
  | ite {env : ValEnv} :
      RunWith ρ P (.term a env c) (.bool b) → RunWith ρ P (.term a env (if b then t else e)) v →
      RunWith ρ P (.term a env (.ite c t e)) v
  | bind {env : ValEnv} :
      RunWith ρ P (.term a env s) u → RunWith ρ P (.term a ((x, u) :: env) t) v →
      RunWith ρ P (.term a env (.bind x s t)) v
  | case {env : ValEnv} {cases : List (Pat × Term)} :
      RunWith ρ P (.term a env s) u → RunWith ρ P (.arms a env u cases) v →
      RunWith ρ P (.term a env (.case s cases)) v
  | app {env : ValEnv} {first : Bool} :
      RunWith ρ P (.term a env s) f → RunWith ρ P (.term a env t) u → RunWith ρ P (.apply f u) v →
      RunWith ρ P (.term a env (.app s t first)) v
  /-- A function with a contract. -/
  | fn {env : ValEnv} :
      P.fn? f = some g → g.params ≠ [] → RunWith ρ P (.term a env (.ref (.value f))) (.fn f [])
  /-- One without parameters is its value. -/
  | const {env : ValEnv} : P.fn? f = some g → g.params = [] →
      RunWith ρ P (.term ρ.code [] g.body) v →
      RunWith ρ P (.term a env (.ref (.value f))) v
  | value {env : ValEnv} :
      P.fn? f = none → P.def? (.value f) = some t → RunWith ρ P (.term (ρ.under a) [] t) v →
      RunWith ρ P (.term a env (.ref (.value f))) v
  | method {env : ValEnv} : P.def? (.method f) = some t → RunWith ρ P (.term (ρ.under a) [] t) v →
      RunWith ρ P (.term a env (.ref (.method f))) v
  | operator {env : ValEnv} : P.def? (.operator f) = some t → RunWith ρ P (.term a [] t) v →
      RunWith ρ P (.term a env (.ref (.operator f))) v
  | beta {env : ValEnv} : RunWith ρ P (.term a ((x, u) :: env) t) v →
      RunWith ρ P (.apply (.clo a env x t) u) v
  | fill {vs : List Val} : vs.length < c.arity →
      RunWith ρ P (.apply (.con c vs) u) (.con c (vs ++ [u]))
  | more {vs : List Val} : P.fn? f = some g → vs.length + 1 < g.params.length →
      RunWith ρ P (.apply (.fn f vs) u) (.fn f (vs ++ [u]))
  | call {vs : List Val} : P.fn? f = some g → ¬ vs.length + 1 < g.params.length →
      RunWith ρ P (.term ρ.code (bindAll (g.params.map (·.1)) (vs ++ [u]) []) g.body) v →
      RunWith ρ P (.apply (.fn f vs) u) v
  | hit {env bs : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some (some bs) → RunWith ρ P (.term a (extend bs env) t) v →
      RunWith ρ P (.arms a env u ((p, t) :: rest)) v
  | miss {env : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some none → RunWith ρ P (.arms a env u rest) v →
      RunWith ρ P (.arms a env u ((p, t) :: rest)) v

/-- What a program computes. -/
abbrev Run (P : Program) : Job → Val → Prop := RunWith .program P

/-- A term has one value at most. -/
theorem RunWith.det {ρ : Rules} {P : Program} {j : Job} {v w : Val} (h : RunWith ρ P j v)
    (h' : RunWith ρ P j w) : v = w := by
  induction h generalizing w <;> cases h' <;> grind

theorem Run.det {P : Program} {j : Job} {v w : Val} (h : Run P j v) (h' : Run P j w) : v = w :=
  RunWith.det h h'

mutual
/-- `v` is a value of the type, its numbers all `Int`s. Nothing is asked of a value of a type
parameter, nor of a function: the checker never looks into one. -/
def HasTy (P : Program) : Val → Ty → Prop
  | .int n, .int => inRange 32 true n
  | .bool _, .bool => True
  | .unit, .unit => True
  | .con c vs, .tuple ts => c = .tuple ts.length ∧ HasTys P vs ts
  | .con c vs, .data d args => ∃ decl k ts, P.decl? d = some decl ∧ (k, ts) ∈ decl.ctors ∧
      c = .data d k ts.length ∧ HasTys P vs (Ty.insts decl.params args ts)
  | _, .rigid _ => True
  | _, .fn _ _ => True
  | _, .refused => True
  | _, _ => False
def HasTys (P : Program) : List Val → List Ty → Prop
  | [], [] => True
  | v :: vs, t :: ts => HasTy P v t ∧ HasTys P vs ts
  | _, _ => False
end

/-- The clause is true: it has the value `true` over the integers. -/
def HoldsWith (ρ : Rules) (P : Program) (env : ValEnv) (clause : Term) : Prop :=
  RunWith ρ P (.term .exact env clause) (.bool true)

/-- The predicate is true of the result. -/
def HoldsOfWith (ρ : Rules) (P : Program) (env : ValEnv) (result : Val) (clause : Term) : Prop :=
  ∃ f, RunWith ρ P (.term .exact env clause) f ∧ RunWith ρ P (.apply f result) (.bool true)

/-- What a contract promises of a body that computes by these rules. -/
def MeetsWith (ρ : Rules) (P : Program) (g : Fn) : Prop :=
  ∀ args : List Val, HasTys P args (g.params.map (·.2)) →
    let env := bindAll (g.params.map (·.1)) args []
    (∀ r ∈ g.requires, HoldsWith ρ P env r) →
    ∃ v, RunWith ρ P (.term ρ.code env g.body) v ∧ HasTy P v g.result ∧
      ∀ e ∈ g.ensures, HoldsOfWith ρ P env v e

abbrev Holds : Program → ValEnv → Term → Prop := HoldsWith .program
abbrev HoldsOf : Program → ValEnv → Val → Term → Prop := HoldsOfWith .program

/-- **What a contract promises**, of the program. -/
abbrev Meets : Program → Fn → Prop := MeetsWith .program

end Flick.Contract
