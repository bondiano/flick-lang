import Formal.Contract.Run

/-!
# A clause as the program would compute it

A contract is read over the integers, so a clause is no program: `x + 1 > x` is true of every
`x`, and false of the largest `Int` once `+` wraps. The two readings agree where each result in
the clause is an `Int`. The arithmetic `ranged` has a value just there (`Arith.result`), and
`Run.ranged` gives that value to both of the others.

`Meets` asks for no such thing, as the checker does not: a range is an obligation of a body.
Whoever runs a clause, or compares two revisions by it, has to show it besides
(`docs/formal/revision-comparison.md`, section 3). `HoldsOf.wrapped` is then what a contract says
of the program's own arithmetic.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-- `b` in the place of `ranged`. -/
def Arith.as (b : Arith) : Arith → Arith
  | .ranged => b
  | a => a

mutual
def Val.as (b : Arith) : Val → Val
  | .con c vs => .con c (Val.asAll b vs)
  | .fn f vs => .fn f (Val.asAll b vs)
  | .clo a env x t => .clo (b.as a) (Val.asEnv b env) x t
  | v => v
def Val.asAll (b : Arith) : List Val → List Val
  | [] => []
  | v :: vs => v.as b :: Val.asAll b vs
def Val.asEnv (b : Arith) : List (Name × Val) → List (Name × Val)
  | [] => []
  | (x, v) :: env => (x, v.as b) :: Val.asEnv b env
end

def Job.as (b : Arith) : Job → Job
  | .term a env t => .term (b.as a) (Val.asEnv b env) t
  | .apply f u => .apply (f.as b) (u.as b)
  | .arms a env v cases => .arms (b.as a) (Val.asEnv b env) (v.as b) cases

theorem asAll_eq (b : Arith) : (vs : List Val) → Val.asAll b vs = vs.map (Val.as b)
  | [] => rfl
  | v :: vs => by simp only [Val.asAll, List.map_cons, asAll_eq b vs]

theorem asEnv_eq (b : Arith) : (env : ValEnv) →
    Val.asEnv b env = env.map fun p => (p.1, p.2.as b)
  | [] => rfl
  | (x, v) :: env => by simp only [Val.asEnv, List.map_cons, asEnv_eq b env]

theorem lookup_as (b : Arith) {x : Name} : (env : ValEnv) →
    (Val.asEnv b env).lookup x = (env.lookup x).map (Val.as b)
  | [] => rfl
  | (y, v) :: env => by
    simp only [Val.asEnv, List.lookup_cons]
    split
    · rfl
    · exact lookup_as b env

theorem bindAll_as (b : Arith) (names : List Name) (vs : List Val) (env : ValEnv) :
    Val.asEnv b (bindAll names vs env) = bindAll names (Val.asAll b vs) (Val.asEnv b env) := by
  simp only [bindAll, asEnv_eq, asAll_eq, List.map_append, List.map_reverse, List.zip_map_right]
  rfl

theorem extend_as (b : Arith) (bs env : ValEnv) :
    Val.asEnv b (extend bs env) = extend (Val.asEnv b bs) (Val.asEnv b env) := by
  simp only [extend, asEnv_eq, List.map_append, List.map_reverse]

mutual
theorem run_as (b : Arith) : (p : Pat) → (v : Val) →
    p.run (v.as b) = (p.run v).map (Option.map (Val.asEnv b))
  | .wild, _ | .bind _, _ => by simp [Pat.run, Val.asEnv]
  | .int k, v => by
    cases v <;> simp only [Pat.run, Val.as, Option.map_none, Option.map_some]
    split <;> rfl
  | .bool c, v => by
    cases v <;> simp only [Pat.run, Val.as, Option.map_none, Option.map_some]
    split <;> rfl
  | .unit, v => by cases v <;> simp [Pat.run, Val.as, Val.asEnv]
  | .con c ps, v => by
    cases v <;> simp only [Pat.run, Val.as, Option.map_none]
    split
    · exact runs_as b ps _
    · rfl
theorem runs_as (b : Arith) : (ps : List Pat) → (vs : List Val) →
    Pat.runs ps (Val.asAll b vs) = (Pat.runs ps vs).map (Option.map (Val.asEnv b))
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [Val.asAll, Pat.runs, run_as b p v, runs_as b ps vs]
    rcases p.run v with _ | _ | bs
    · rfl
    · rfl
    · rcases Pat.runs ps vs with _ | _ | cs
      · rfl
      · rfl
      · simp [asEnv_eq]
end

theorem result_as (b : Arith) {a : Arith} {n r : Int} (h : a.result n = some r) :
    (b.as a).result n = some r := by
  cases a
  · exact h
  · exact h
  · simp only [Arith.result] at h
    split at h
    · next hr =>
      simp only [Option.some.injEq] at h
      subst h
      cases b
      · exact congrArg some (wrap_eq_iff.mpr (inRange_iff.mpr hr))
      · rfl
      · simp [Arith.as, Arith.result, hr]
    · simp at h

/-- **A value whose every step is an `Int`** is the value in either of the other readings. -/
theorem Run.ranged {P : Program} {j : Job} {v : Val} (b : Arith) (h : Run P j v) :
    Run P (j.as b) (v.as b) := by
  induction h with
  | var h => exact .var (by rw [lookup_as, h]; rfl)
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | con => exact .con
  | lam => exact .lam
  | add _ _ h iha ihb => exact .add iha ihb (result_as b h)
  | sub _ _ h iha ihb => exact .sub iha ihb (result_as b h)
  | neg _ h iha => exact .neg iha (result_as b h)
  | cmp _ _ iha ihb => exact .cmp iha ihb
  | boolEq _ _ iha ihb => exact .boolEq iha ihb
  | tagEq _ _ iha ihb => exact .tagEq iha ihb
  | not _ ih => exact .not ih
  | and _ ih => exact .and ih
  | or _ ih => exact .or ih
  | ite _ _ ihc ih => exact .ite ihc ih
  | bind _ _ iha ihb => exact .bind iha ihb
  | case _ _ iha ihb => exact .case iha ihb
  | app _ _ _ ihf iha ih => exact .app ihf iha ih
  | fn hg hne => exact .fn hg hne
  | const hg hnil _ ih => exact .const hg hnil ih
  | value hf ht _ ih => exact .value hf ht ih
  | method ht _ ih => exact .method ht ih
  | operator ht _ ih => exact .operator ht ih
  | beta _ ih => exact .beta ih
  | fill h =>
    simp only [Job.as, Val.as, asAll_eq, List.map_append]
    exact .fill (by simpa using h)
  | more hg h =>
    simp only [Job.as, Val.as, asAll_eq, List.map_append]
    exact .more hg (by simpa using h)
  | call hg h _ ih =>
    refine .call hg (by simpa [asAll_eq] using h) ?_
    simp only [Job.as, bindAll_as, asAll_eq, List.map_append] at ih ⊢
    exact ih
  | hit hp _ ih =>
    simp only [Job.as, extend_as] at ih
    exact .hit (by rw [run_as, hp]; rfl) ih
  | miss hp _ ih => exact .miss (by rw [run_as, hp]; rfl) ih

/-- The value `c` of a predicate at a result, in one way to compute. -/
def Reads (P : Program) (a : Arith) (env : ValEnv) (result : Val) (clause : Term) (c : Bool) :
    Prop := ∃ f, Run P (.term a env clause) f ∧ Run P (.apply f result) (.bool c)

/-- No function in the values computes in `ranged`: so are all of a program. -/
def Plain (env : ValEnv) (result : Val) : Prop :=
  ∀ b : Arith, Val.asEnv b env = env ∧ result.as b = result

/-- Where a clause has a value in `ranged`, the program computes the value that the contract
means. -/
theorem Reads.ranged {P : Program} {env : ValEnv} {result : Val} {clause : Term} {c : Bool}
    (hp : Plain env result) (b : Arith) (h : Reads P .ranged env result clause c) :
    Reads P b env result clause c := by
  obtain ⟨f, h1, h2⟩ := h
  have h1 := h1.ranged b
  have h2 := h2.ranged b
  simp only [Job.as, (hp b).1, (hp b).2, Val.as, Arith.as] at h1 h2
  exact ⟨f.as b, h1, h2⟩

/-- **What a contract says of the program's own arithmetic**: an `ensure` clause that has a value
in `ranged` at the arguments and the result is true as the program would compute it. -/
theorem HoldsOf.wrapped {P : Program} {env : ValEnv} {result : Val} {clause : Term} {c : Bool}
    (hp : Plain env result) (h : HoldsOf P env result clause)
    (hr : Reads P .ranged env result clause c) : Reads P .wraps env result clause true := by
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨g, h3, h4⟩ := hr.ranged hp .exact
  obtain rfl := h1.det h3
  have := h2.det h4
  simp only [Val.bool.injEq] at this
  subst this
  exact hr.ranged hp .wraps

end Flick.Contract
