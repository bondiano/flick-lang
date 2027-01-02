import Formal.Revision.Close
import Formal.Revision.Equal

/-!
# The statement about two bodies

`equality.rs`: that two bodies give the same value is shown as the contract of one more function,
which the ordinary checker proves. It has the parameters of the old function and its `require`
clauses, its result is a `Bool`, and the contract promises `true`. Its body compares both closed
bodies. Each type parameter is `Int` in it, and a data type that both revisions declare is declared
as in the new one.
-/

namespace Flick.Contract

/-- One revision of a function, as the statement takes it. -/
structure Revised where
  program : Program
  fn : Fn
  /-- The definitions that the body and the clauses reach, each in front of those it names. -/
  defs : List Def
  /-- The names of its data types in the statement. Those in the type of the function stay. -/
  ren : Name → Name
  /-- The same for the clauses. There only those in the types of the parameters stay. -/
  clauseRen : Name → Name
  /-- The names of its parameters in a statement that is over them. One that the source does not
  name has another there (`Revised.Asked`). -/
  asked : List Name := fn.params.map (·.1)

/-- The term with its definitions in place. -/
def Revised.close (R : Revised) (r : Name → Name) (t : Term) : Term :=
  t.close (Ctor.ren r) fun d => (R.program.closeDefs (Ctor.ren r) R.defs).lookup d

def Revised.names (R : Revised) : List Name := R.fn.params.map (·.1)

/-- The parameters of a closed term of the function. -/
def Revised.params (R : Revised) : List (Name × Ty) := R.fn.params.map fun p => (p.1, p.2.atInt)

theorem Revised.params_names (R : Revised) : R.params.map (·.1) = R.names := by
  simp [params, names]

theorem Ty.atInts_length : (ts : List Ty) → (Ty.atInts ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Ty.atInts, Ty.atInts_length ts]

/-- Whether the parameters have the same names and types. -/
def sameParams (ps qs : List (Name × Ty)) : Bool :=
  ps.map (·.1) == qs.map (·.1) && Ty.beqs (ps.map (·.2)) (qs.map (·.2))

theorem sameParams_names {ps qs : List (Name × Ty)} (h : sameParams ps qs = true) :
    ps.map (·.1) = qs.map (·.1) := by
  simp only [sameParams, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- The body over the parameters `ps`. Where its own are others it is applied to them. -/
def applied (ps qs : List (Name × Ty)) (body : Term) : Term :=
  if sameParams qs ps then body
  else (ps.map (·.1)).foldl (fun f x => .app f (.var x) false) (lams (qs.map (·.1)) body)

/-- A name after all of these. In Rust a `$` in front keeps a name apart. -/
def above (names : List Name) : Nat := names.foldr max 0 + 1

/-- `old == new`, each evaluated once. -/
def equalBodies (S : Program) (fuel : Nat) (ty : Ty) (old new : Term) (b : Nat) : Option Term :=
  match ty with
  | .int => some (.cmp .eq old new)
  | .bool => some (.boolEq true old new)
  | ty => (equalTerm S fuel ty (.var b) (.var (b + 1)) (b + 2)).map fun equal =>
      .bind b old (.bind (b + 1) new equal)

/-- What declares data types in the statement: the new body, the clauses assumed, the old body. -/
def bodyParts (old new : Revised) : List ((Name → Name) × Program) :=
  (new.ren, new.program) :: (old.fn.requires.map (fun _ => (old.clauseRen, old.program)) ++
    [(old.ren, old.program)])

/-- The statement, or `none` where the type of the result has no equality or a name is left
open. It is over the parameters of the old function. -/
def statement (fuel : Nat) (old new : Revised) : Option (Program × Fn) :=
  let S := declaring (bodyParts old new)
  let params := old.asked.zip (Ty.atInts (old.fn.params.map (·.2)))
  let body := old.close old.ren old.fn.body
  let body' := new.close new.ren new.fn.body
  let requires := old.fn.requires.map (old.close old.clauseRen)
  if (body :: body' :: requires).all (·.refs.isEmpty) then
    (equalBodies S fuel old.fn.result.atInt body (applied params new.params body')
      (above (old.asked ++ new.names))).map fun equal =>
        (S, { params, result := .bool, requires, ensures := [.lam 0 (.var 0)], body := equal })
  else none

variable {P Q S : Program} {a : Arith}

theorem lt_above {x : Name} : {names : List Name} → x ∈ names → x < above names
  | y :: names, h => by
    simp only [above, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_above h) (Nat.succ_le_succ (Nat.le_max_right _ _))

/-- The parameters applied to the arguments that `xs` holds. -/
theorem apps_run {ρ : Rules} {body : Term} {w : Val} {env : ValEnv} :
    (ys xs : List Name) → (ws : List Val) →
    {inner : ValEnv} → {f : Term} → ys.length = ws.length → xs.length = ws.length →
    (∀ p ∈ xs.zip ws, env.lookup p.1 = some p.2) →
    (∀ u, RunWith ρ S (.term a inner (lams ys body)) u → RunWith ρ S (.term a env f) u) →
    RunWith ρ S (.term a (bindAll ys ws inner) body) w →
    RunWith ρ S (.term a env (xs.foldl (fun f x => .app f (.var x) false) f)) w
  | [], [], [], _, _, _, _, _, hf, h => hf _ h
  | y :: ys, x :: xs, u :: ws, inner, f, hy, hx, henv, hf, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hy hx
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at henv
    refine apps_run ys xs ws (inner := (y, u) :: inner) hy hx henv.2 (fun r hr => ?_)
      (by simpa [bindAll] using h)
    exact .app (hf _ .lam) (.var henv.1) (.beta hr)
  | [], _ :: _, [], _, _, _, hx, _, _, _ | _ :: _, [], _ :: _, _, _, _, hx, _, _, _ => by
    simp at hx
  | [], _, _ :: _, _, _, hy, _, _, _, _ | _ :: _, _, [], _, _, hy, _, _, _, _ => by simp at hy

theorem bindAll_other {x : Name} : {xs : List Name} → {ws : List Val} → {env : ValEnv} →
    x ∉ xs → (bindAll xs ws env).lookup x = env.lookup x
  | [], _, _, _ | _ :: _, [], _, _ => by simp [bindAll]
  | y :: xs, w :: ws, env, h => by
    simp only [List.mem_cons, not_or] at h
    have : bindAll (y :: xs) (w :: ws) env = bindAll xs ws ((y, w) :: env) := by simp [bindAll]
    rw [this, bindAll_other h.2, List.lookup_cons, show (x == y) = false by simpa using h.1]

theorem bindAll_lookup : {xs : List Name} → {ws : List Val} → {env : ValEnv} → xs.Nodup →
    ∀ p ∈ xs.zip ws, (bindAll xs ws env).lookup p.1 = some p.2
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, w :: ws, env, hn, p, hp => by
    have : bindAll (x :: xs) (w :: ws) env = bindAll xs ws ((x, w) :: env) := by simp [bindAll]
    rw [this]
    simp only [List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [bindAll_other hn.1]; simp
    · exact bindAll_lookup hn.2 p hp

end Flick.Contract
