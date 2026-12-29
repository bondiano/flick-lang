import Formal.Contract.Term

/-!
# What a contract means

One relation gives the terms of a contract their value, `Run`. It has three ways to do
arithmetic (`Arith`): a program wraps to signed 32 bits, a clause computes over the integers,
and a clause read as an expression whose every result must be an `Int` has no value where one is
not. A definition a clause names is a function of the program, so it wraps; a method of an
instance is read as the clause is, as the compiler reads `+` through `Numeric Int`.

`Meets` is the meaning of a contract: for every arguments of the parameters' types at which each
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

inductive Run (P : Program) : Job → Val → Prop where
  | var {env : ValEnv} : env.lookup x = some v → Run P (.term a env (.var x)) v
  | int {env : ValEnv} : Run P (.term a env (.int n)) (.int n)
  | bool {env : ValEnv} : Run P (.term a env (.bool b)) (.bool b)
  | unit {env : ValEnv} : Run P (.term a env .unit) .unit
  | con {env : ValEnv} : Run P (.term a env (.con c)) (.con c [])
  | lam {env : ValEnv} : Run P (.term a env (.lam x t)) (.clo a env x t)
  | add {env : ValEnv} : Run P (.term a env s) (.int m) → Run P (.term a env t) (.int n) →
      a.result (m + n) = some r → Run P (.term a env (.add s t)) (.int r)
  | sub {env : ValEnv} : Run P (.term a env s) (.int m) → Run P (.term a env t) (.int n) →
      a.result (m - n) = some r → Run P (.term a env (.sub s t)) (.int r)
  | neg {env : ValEnv} : Run P (.term a env s) (.int m) → a.result (-m) = some r →
      Run P (.term a env (.neg s)) (.int r)
  | cmp {env : ValEnv} {op : Cmp} :
      Run P (.term a env s) (.int m) → Run P (.term a env t) (.int n) →
      Run P (.term a env (.cmp op s t)) (.bool (op.eval m n))
  | boolEq {env : ValEnv} : Run P (.term a env s) (.bool b) → Run P (.term a env t) (.bool c) →
      Run P (.term a env (.boolEq e s t)) (.bool ((b == c) == e))
  | tagEq {env : ValEnv} {us vs : List Val} :
      Run P (.term a env s) (.con c us) → Run P (.term a env t) (.con d vs) →
      Run P (.term a env (.tagEq e s t)) (.bool ((c == d) == e))
  | not {env : ValEnv} : Run P (.term a env s) (.bool b) → Run P (.term a env (.not s)) (.bool (!b))
  | and {env : ValEnv} :
      Run P (.term a env (.ite s t (.bool false))) v → Run P (.term a env (.and s t)) v
  | or {env : ValEnv} :
      Run P (.term a env (.ite s (.bool true) t)) v → Run P (.term a env (.or s t)) v
  | ite {env : ValEnv} :
      Run P (.term a env c) (.bool b) → Run P (.term a env (if b then t else e)) v →
      Run P (.term a env (.ite c t e)) v
  | bind {env : ValEnv} : Run P (.term a env s) u → Run P (.term a ((x, u) :: env) t) v →
      Run P (.term a env (.bind x s t)) v
  | case {env : ValEnv} {cases : List (Pat × Term)} :
      Run P (.term a env s) u → Run P (.arms a env u cases) v →
      Run P (.term a env (.case s cases)) v
  | app {env : ValEnv} {first : Bool} :
      Run P (.term a env s) f → Run P (.term a env t) u → Run P (.apply f u) v →
      Run P (.term a env (.app s t first)) v
  /-- A function with a contract. -/
  | fn {env : ValEnv} :
      P.fn? f = some g → g.params ≠ [] → Run P (.term a env (.ref (.value f))) (.fn f [])
  /-- One without parameters is its value. -/
  | const {env : ValEnv} : P.fn? f = some g → g.params = [] → Run P (.term .wraps [] g.body) v →
      Run P (.term a env (.ref (.value f))) v
  | value {env : ValEnv} :
      P.fn? f = none → P.def? (.value f) = some t → Run P (.term .wraps [] t) v →
      Run P (.term a env (.ref (.value f))) v
  | method {env : ValEnv} : P.def? (.method f) = some t → Run P (.term a [] t) v →
      Run P (.term a env (.ref (.method f))) v
  | beta {env : ValEnv} : Run P (.term a ((x, u) :: env) t) v → Run P (.apply (.clo a env x t) u) v
  | fill {vs : List Val} : vs.length < c.arity → Run P (.apply (.con c vs) u) (.con c (vs ++ [u]))
  | more {vs : List Val} : P.fn? f = some g → vs.length + 1 < g.params.length →
      Run P (.apply (.fn f vs) u) (.fn f (vs ++ [u]))
  | call {vs : List Val} : P.fn? f = some g → ¬ vs.length + 1 < g.params.length →
      Run P (.term .wraps (bindAll (g.params.map (·.1)) (vs ++ [u]) []) g.body) v →
      Run P (.apply (.fn f vs) u) v
  | hit {env bs : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some (some bs) → Run P (.term a (extend bs env) t) v →
      Run P (.arms a env u ((p, t) :: rest)) v
  | miss {env : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some none → Run P (.arms a env u rest) v →
      Run P (.arms a env u ((p, t) :: rest)) v

/-- A term has one value at most. -/
theorem Run.det {P : Program} {j : Job} {v w : Val} (h : Run P j v) (h' : Run P j w) : v = w := by
  induction h generalizing w <;> cases h' <;> grind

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
def Holds (P : Program) (env : ValEnv) (clause : Term) : Prop :=
  Run P (.term .exact env clause) (.bool true)

/-- The predicate is true of the result. -/
def HoldsOf (P : Program) (env : ValEnv) (result : Val) (clause : Term) : Prop :=
  ∃ f, Run P (.term .exact env clause) f ∧ Run P (.apply f result) (.bool true)

/-- **What a contract promises.** -/
def Meets (P : Program) (g : Fn) : Prop :=
  ∀ args : List Val, HasTys P args (g.params.map (·.2)) →
    let env := bindAll (g.params.map (·.1)) args []
    (∀ r ∈ g.requires, Holds P env r) →
    ∃ v, Run P (.term .wraps env g.body) v ∧ HasTy P v g.result ∧
      ∀ e ∈ g.ensures, HoldsOf P env v e

end Flick.Contract
