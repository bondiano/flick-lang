import Formal.Contract.Run

/-!
# A term that reads only some names

A clause without a function of its own (`Term.reads`) has the same value wherever the names it
reads have the same values: `RunWith.agree`. So a clause about one state says the same of a state
before a step and of one after it, whatever else has a name there.
-/

namespace Flick.Contract

mutual
/-- The names a pattern binds. -/
def Pat.names : Pat → List Name
  | .bind x => [x]
  | .con _ ps => Pat.namesAll ps
  | _ => []
def Pat.namesAll : List Pat → List Name
  | [] => []
  | p :: ps => p.names ++ Pat.namesAll ps
end

mutual
/-- The term makes no function and reads no name outside `xs`. -/
def Term.reads (xs : List Name) : Term → Bool
  | .var x => xs.contains x
  | .int _ | .bool _ | .unit | .con _ | .ref _ => true
  | .add a b | .sub a b | .cmp _ a b | .boolEq _ a b | .tagEq _ a b | .and a b | .or a b
  | .app a b _ => a.reads xs && b.reads xs
  | .neg a | .not a => a.reads xs
  | .ite c t e => c.reads xs && t.reads xs && e.reads xs
  | .lam _ _ => false
  | .case s arms => s.reads xs && Term.armsRead xs arms
  | .bind x s t => s.reads xs && t.reads (x :: xs)
def Term.armsRead (xs : List Name) : List (Pat × Term) → Bool
  | [] => true
  | (p, t) :: rest => t.reads (p.names ++ xs) && Term.armsRead xs rest
end

/-- The names of `xs` have the same values, or none, in both. -/
def Agree (xs : List Name) (env env' : ValEnv) : Prop :=
  ∀ x ∈ xs, env.lookup x = env'.lookup x

theorem Agree.cons {xs : List Name} {env env' : ValEnv} (h : Agree xs env env') (x : Name)
    (v : Val) : Agree (x :: xs) ((x, v) :: env) ((x, v) :: env') := by
  intro y hy
  by_cases hyx : y = x
  · simp [hyx]
  · have hne : (y == x) = false := by simpa using hyx
    simp only [List.lookup, hne]
    exact h y ((List.mem_cons.mp hy).resolve_left hyx)

mutual
/-- A pattern that takes a value gives a value to each of its names. -/
theorem Pat.run_names : (p : Pat) → {v : Val} → {bs : ValEnv} → p.run v = some (some bs) →
    bs.map (·.1) = p.names
  | .wild, _, _, h => by simp [Pat.run] at h; simp [← h, Pat.names]
  | .bind x, _, _, h => by simp [Pat.run] at h; simp [← h, Pat.names]
  | .int k, v, _, h => by cases v <;> simp_all [Pat.run, Pat.names]
  | .bool b, v, _, h => by cases v <;> simp_all [Pat.run, Pat.names]
  | .unit, v, _, h => by cases v <;> simp_all [Pat.run, Pat.names]
  | .con c ps, v, bs, h => by
    cases v <;> simp only [Pat.run, reduceCtorEq] at h
    split at h
    · simpa [Pat.names] using Pat.runs_names ps h
    · simp at h
theorem Pat.runs_names : (ps : List Pat) → {vs : List Val} → {bs : ValEnv} →
    Pat.runs ps vs = some (some bs) → bs.map (·.1) = Pat.namesAll ps
  | [], vs, _, h => by cases vs <;> simp_all [Pat.runs, Pat.namesAll]
  | p :: ps, vs, bs, h => by
    cases vs with
    | nil => simp [Pat.runs] at h
    | cons v vs =>
      simp only [Pat.runs] at h
      split at h
      · simp at h
      · simp at h
      · next as has =>
        split at h
        · simp at h
        · simp at h
        · next cs hcs =>
          simp only [Option.some.injEq] at h
          simp [← h, Pat.namesAll, Pat.run_names p has, Pat.runs_names ps hcs]
end

theorem lookup_append {α : Type} (x : Name) : (as bs : List (Name × α)) →
    (as ++ bs).lookup x = (as.lookup x).or (bs.lookup x)
  | [], _ => by simp
  | (y, a) :: as, bs => by
    simp only [List.cons_append, List.lookup]
    split <;> simp_all [lookup_append x as bs]

theorem lookup_isSome {α : Type} (x : Name) : (as : List (Name × α)) → x ∈ as.map (·.1) →
    (as.lookup x).isSome
  | [], h => by simp at h
  | (y, a) :: as, h => by
    simp only [List.lookup]
    split
    · simp
    · next hne =>
      refine lookup_isSome x as ?_
      simp only [List.map_cons, List.mem_cons] at h
      exact h.resolve_left (by simpa using hne)

theorem Agree.extend {xs : List Name} {env env' : ValEnv} (h : Agree xs env env') {p : Pat}
    {v : Val} {bs : ValEnv} (hp : p.run v = some (some bs)) :
    Agree (p.names ++ xs) (Contract.extend bs env) (Contract.extend bs env') := by
  intro x hx
  simp only [Contract.extend, lookup_append]
  rcases List.mem_append.mp hx with hx | hx
  · have : ((bs.reverse).lookup x).isSome := by
      apply lookup_isSome
      rw [List.map_reverse, List.mem_reverse, Pat.run_names p hp]
      exact hx
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    simp [hw]
  · rw [h x hx]

/-- What a job that reads only `xs` is where those names have the same values. -/
@[reducible] def Job.Moved (ρ : Rules) (P : Program) (v : Val) : Job → Prop
  | .term a env t => ∀ xs env', t.reads xs → Agree xs env env' → RunWith ρ P (.term a env' t) v
  | .arms a env u rest => ∀ xs env', Term.armsRead xs rest → Agree xs env env' →
      RunWith ρ P (.arms a env' u rest) v
  | .apply _ _ => True

theorem RunWith.moved {ρ : Rules} {P : Program} {j : Job} {v : Val} (h : RunWith ρ P j v) :
    j.Moved ρ P v := by
  induction h with
  | var hx =>
    intro xs env' ht hag
    exact .var (by rw [← hag _ (by simpa [Term.reads] using ht)]; exact hx)
  | int => exact fun _ _ _ _ => .int
  | bool => exact fun _ _ _ _ => .bool
  | unit => exact fun _ _ _ _ => .unit
  | con => exact fun _ _ _ _ => .con
  | lam => intro xs env' ht; simp [Term.reads] at ht
  | add _ _ hr ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .add (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag) hr
  | sub _ _ hr ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .sub (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag) hr
  | neg _ hr ih =>
    intro xs env' ht hag
    exact .neg (ih _ _ (by simpa [Term.reads] using ht) hag) hr
  | cmp _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .cmp (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag)
  | boolEq _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .boolEq (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag)
  | tagEq _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .tagEq (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag)
  | not _ ih =>
    intro xs env' ht hag
    exact .not (ih _ _ (by simpa [Term.reads] using ht) hag)
  | and _ ih =>
    intro xs env' ht hag
    exact .and (ih _ _ (by simpa [Term.reads] using ht) hag)
  | or _ ih =>
    intro xs env' ht hag
    exact .or (ih _ _ (by simpa [Term.reads] using ht) hag)
  | ite _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    refine .ite (ih₁ _ _ ht.1.1 hag) (ih₂ _ _ ?_ hag)
    split
    · exact ht.1.2
    · exact ht.2
  | bind _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .bind (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 (hag.cons _ _))
  | case _ _ ih₁ ih₂ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .case (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag)
  | app _ _ happ ih₁ ih₂ _ =>
    intro xs env' ht hag
    simp only [Term.reads, Bool.and_eq_true] at ht
    exact .app (ih₁ _ _ ht.1 hag) (ih₂ _ _ ht.2 hag) happ
  | fn hg hp => exact fun _ _ _ _ => .fn hg hp
  | const hg hp hr _ => exact fun _ _ _ _ => .const hg hp hr
  | value hf hd hr _ => exact fun _ _ _ _ => .value hf hd hr
  | method hd hr _ => exact fun _ _ _ _ => .method hd hr
  | operator hd hr _ => exact fun _ _ _ _ => .operator hd hr
  | beta _ _ => trivial
  | fill _ => trivial
  | more _ _ => trivial
  | call _ _ _ _ => trivial
  | hit hp _ ih =>
    intro xs env' ht hag
    simp only [Term.armsRead, Bool.and_eq_true] at ht
    exact .hit hp (ih _ _ ht.1 (hag.extend hp))
  | miss hp _ ih =>
    intro xs env' ht hag
    simp only [Term.armsRead, Bool.and_eq_true] at ht
    exact .miss hp (ih _ _ ht.2 hag)

/-- A term has the same value wherever the names it reads have the same values. -/
theorem RunWith.agree {ρ : Rules} {P : Program} {a : Arith} {env env' : ValEnv} {t : Term}
    {v : Val} {xs : List Name} (h : RunWith ρ P (.term a env t) v) (ht : t.reads xs)
    (hag : Agree xs env env') : RunWith ρ P (.term a env' t) v :=
  h.moved xs env' ht hag

end Flick.Contract
