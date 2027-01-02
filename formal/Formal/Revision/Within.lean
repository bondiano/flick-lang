import Formal.Contract.Run

/-!
# A run that keeps to what each function allows

`Within A P` is `Run P` where each call of a function with a contract has arguments that `A`
allows. What `A` says is left open: that a contract allows the arguments, that they are of the
parameters' types, or nothing (`Within.all`).
-/

namespace Flick.Contract

inductive Within (A : Name → List Val → Prop) (P : Program) : Job → Val → Prop where
  | var {env : ValEnv} : env.lookup x = some v → Within A P (.term a env (.var x)) v
  | int {env : ValEnv} : Within A P (.term a env (.int n)) (.int n)
  | bool {env : ValEnv} : Within A P (.term a env (.bool b)) (.bool b)
  | unit {env : ValEnv} : Within A P (.term a env .unit) .unit
  | con {env : ValEnv} : Within A P (.term a env (.con c)) (.con c [])
  | lam {env : ValEnv} : Within A P (.term a env (.lam x t)) (.clo a env x t)
  | add {env : ValEnv} : Within A P (.term a env s) (.int m) → Within A P (.term a env t) (.int n) →
      a.result (m + n) = some r → Within A P (.term a env (.add s t)) (.int r)
  | sub {env : ValEnv} : Within A P (.term a env s) (.int m) → Within A P (.term a env t) (.int n) →
      a.result (m - n) = some r → Within A P (.term a env (.sub s t)) (.int r)
  | neg {env : ValEnv} : Within A P (.term a env s) (.int m) → a.result (-m) = some r →
      Within A P (.term a env (.neg s)) (.int r)
  | cmp {env : ValEnv} {op : Cmp} :
      Within A P (.term a env s) (.int m) → Within A P (.term a env t) (.int n) →
      Within A P (.term a env (.cmp op s t)) (.bool (op.eval m n))
  | boolEq {env : ValEnv} :
      Within A P (.term a env s) (.bool b) → Within A P (.term a env t) (.bool c) →
      Within A P (.term a env (.boolEq e s t)) (.bool ((b == c) == e))
  | tagEq {env : ValEnv} {us vs : List Val} :
      Within A P (.term a env s) (.con c us) → Within A P (.term a env t) (.con d vs) →
      Within A P (.term a env (.tagEq e s t)) (.bool ((c == d) == e))
  | not {env : ValEnv} : Within A P (.term a env s) (.bool b) →
      Within A P (.term a env (.not s)) (.bool (!b))
  | and {env : ValEnv} :
      Within A P (.term a env (.ite s t (.bool false))) v → Within A P (.term a env (.and s t)) v
  | or {env : ValEnv} :
      Within A P (.term a env (.ite s (.bool true) t)) v → Within A P (.term a env (.or s t)) v
  | ite {env : ValEnv} :
      Within A P (.term a env c) (.bool b) → Within A P (.term a env (if b then t else e)) v →
      Within A P (.term a env (.ite c t e)) v
  | bind {env : ValEnv} : Within A P (.term a env s) u → Within A P (.term a ((x, u) :: env) t) v →
      Within A P (.term a env (.bind x s t)) v
  | case {env : ValEnv} {cases : List (Pat × Term)} :
      Within A P (.term a env s) u → Within A P (.arms a env u cases) v →
      Within A P (.term a env (.case s cases)) v
  | app {env : ValEnv} {first : Bool} :
      Within A P (.term a env s) f → Within A P (.term a env t) u → Within A P (.apply f u) v →
      Within A P (.term a env (.app s t first)) v
  | fn {env : ValEnv} :
      P.fn? f = some g → g.params ≠ [] → Within A P (.term a env (.ref (.value f))) (.fn f [])
  | const {env : ValEnv} : P.fn? f = some g → g.params = [] → A f [] →
      Within A P (.term .wraps [] g.body) v →
      Within A P (.term a env (.ref (.value f))) v
  | value {env : ValEnv} :
      P.fn? f = none → P.def? (.value f) = some t → Within A P (.term .wraps [] t) v →
      Within A P (.term a env (.ref (.value f))) v
  | method {env : ValEnv} : P.def? (.method f) = some t → Within A P (.term .wraps [] t) v →
      Within A P (.term a env (.ref (.method f))) v
  | operator {env : ValEnv} : P.def? (.operator f) = some t → Within A P (.term a [] t) v →
      Within A P (.term a env (.ref (.operator f))) v
  | beta {env : ValEnv} : Within A P (.term a ((x, u) :: env) t) v →
      Within A P (.apply (.clo a env x t) u) v
  | fill {vs : List Val} : vs.length < c.arity →
      Within A P (.apply (.con c vs) u) (.con c (vs ++ [u]))
  | more {vs : List Val} : P.fn? f = some g → vs.length + 1 < g.params.length →
      Within A P (.apply (.fn f vs) u) (.fn f (vs ++ [u]))
  | call {vs : List Val} : P.fn? f = some g → ¬ vs.length + 1 < g.params.length → A f (vs ++ [u]) →
      Within A P (.term .wraps (bindAll (g.params.map (·.1)) (vs ++ [u]) []) g.body) v →
      Within A P (.apply (.fn f vs) u) v
  | hit {env bs : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some (some bs) → Within A P (.term a (extend bs env) t) v →
      Within A P (.arms a env u ((p, t) :: rest)) v
  | miss {env : ValEnv} {rest : List (Pat × Term)} :
      p.run u = some none → Within A P (.arms a env u rest) v →
      Within A P (.arms a env u ((p, t) :: rest)) v

variable {A : Name → List Val → Prop} {P : Program} {j : Job} {v : Val}

theorem Within.run (h : Within A P j v) : Run P j v := by
  induction h with
  | const hg hnil _ _ ih => exact .const hg hnil ih
  | call hg hlen _ _ ih => exact .call hg hlen ih
  | fn hg hne => exact .fn hg hne
  | value hf hd _ ih => exact .value hf hd ih
  | method hd _ ih => exact .method hd ih
  | operator hd _ ih => exact .operator hd ih
  | more hg hlen => exact .more hg hlen
  | hit hp _ ih => exact .hit hp ih
  | miss hp _ ih => exact .miss hp ih
  | _ => constructor <;> assumption

/-- Where everything is allowed the two are the same. -/
theorem Within.all : Within (fun _ _ => True) P j v ↔ Run P j v := by
  refine ⟨Within.run, fun h => ?_⟩
  induction h with
  | const hg hnil _ ih => exact .const hg hnil trivial ih
  | call hg hlen _ ih => exact .call hg hlen trivial ih
  | fn hg hne => exact .fn hg hne
  | value hf hd _ ih => exact .value hf hd ih
  | method hd _ ih => exact .method hd ih
  | operator hd _ ih => exact .operator hd ih
  | more hg hlen => exact .more hg hlen
  | hit hp _ ih => exact .hit hp ih
  | miss hp _ ih => exact .miss hp ih
  | _ => constructor <;> assumption

end Flick.Contract
