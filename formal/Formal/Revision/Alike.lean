import Formal.Revision.Code

/-!
# Values of two revisions

Two values are alike when they are the same up to the code in them. A function carries the names
of its own revision, so it is alike to one of the same code whose variables hold values alike.
A function that is not the same code but gives the same results, one of `R`, is alike to itself.
A value without functions is alike to itself only (`Alike.eq`).
-/

namespace Flick.Contract

/-- A function that still waits for an argument: how it computes, what its names hold, the
parameter and the body. A function with a contract is seen as the lambda of its code. -/
def Val.view (P : Program) : Val → Option (Arith × ValEnv × Name × Term)
  | .clo a env x t => some (a, env, x, t)
  | .fn f vs =>
    match P.fn? f with
    | none => none
    | some g =>
      match (g.params.map (·.1)).drop vs.length with
      | [] => none
      | x :: rest => some (.wraps, bindAll (g.params.map (·.1)) vs [], x, lams rest g.body)
  | _ => none

mutual
/-- Alike in `P` and in `Q`. The code in the values names only definitions of `S`. -/
inductive Alike (P Q : Program) (S : Def → Prop) (R : Name → Prop) : Val → Val → Prop
  | int : Alike P Q S R (.int n) (.int n)
  | bool : Alike P Q S R (.bool b) (.bool b)
  | unit : Alike P Q S R .unit .unit
  | con {vs ws : List Val} : AlikeAll P Q S R vs ws → Alike P Q S R (.con c vs) (.con c ws)
  | fn {vs ws : List Val} : R f → AlikeAll P Q S R vs ws → Alike P Q S R (.fn f vs) (.fn f ws)
  | code {env env' : ValEnv} : v.view P = some (a, env, x, t) → w.view Q = some (a, env', y, u) →
      t.canon (x :: env.map (·.1)) = u.canon (y :: env'.map (·.1)) → (∀ d ∈ t.refs, S d) →
      AlikeAll P Q S R (env.map (·.2)) (env'.map (·.2)) → Alike P Q S R v w
inductive AlikeAll (P Q : Program) (S : Def → Prop) (R : Name → Prop) : List Val → List Val → Prop
  | nil : AlikeAll P Q S R [] []
  | cons {vs ws : List Val} : Alike P Q S R v w → AlikeAll P Q S R vs ws →
      AlikeAll P Q S R (v :: vs) (w :: ws)
end

mutual
/-- There is no function in the value. -/
def Val.plain : Val → Bool
  | .int _ | .bool _ | .unit => true
  | .con _ vs => Val.plainAll vs
  | .clo .. | .fn .. => false
def Val.plainAll : List Val → Bool
  | [] => true
  | v :: vs => v.plain && Val.plainAll vs
end

theorem Val.plainAll_iff : {vs : List Val} → (Val.plainAll vs = true ↔ ∀ v ∈ vs, v.plain)
  | [] => by simp [Val.plainAll]
  | v :: vs => by simp [Val.plainAll, Val.plainAll_iff (vs := vs)]

variable {P Q : Program} {S : Def → Prop} {R : Name → Prop}

theorem Val.view_plain {v : Val} (h : v.plain) : v.view P = none := by
  cases v <;> simp_all [Val.plain, Val.view]

mutual
theorem Alike.eq : (v : Val) → {w : Val} → v.plain ∨ w.plain → Alike P Q S R v w → v = w
  | .int _, _, _, .int | .bool _, _, _, .bool | .unit, _, _, .unit => rfl
  | .con _ vs, _, h, .con hs => by rw [AlikeAll.eq vs (by simpa [Val.plain] using h) hs]
  | .fn .., _, h, .fn .. => by simp [Val.plain] at h
  | v, w, h, .code hv hw .. => by
    rcases h with h | h
    · simp [Val.view_plain h] at hv
    · simp [Val.view_plain h] at hw
theorem AlikeAll.eq : (vs : List Val) → {ws : List Val} → Val.plainAll vs ∨ Val.plainAll ws →
    AlikeAll P Q S R vs ws → vs = ws
  | [], _, _, .nil => rfl
  | v :: vs, _, h, .cons hv hvs => by
    simp only [Val.plainAll, Bool.and_eq_true] at h
    rw [Alike.eq v (h.imp (·.1) (·.1)) hv, AlikeAll.eq vs (h.imp (·.2) (·.2)) hvs]
end

mutual
theorem Alike.of_plain : (v : Val) → v.plain → Alike P Q S R v v
  | .int _, _ => .int
  | .bool _, _ => .bool
  | .unit, _ => .unit
  | .con _ vs, h => .con (AlikeAll.of_plain vs (by simpa [Val.plain] using h))
  | .clo .., h | .fn .., h => by simp [Val.plain] at h
theorem AlikeAll.of_plain : (vs : List Val) → Val.plainAll vs → AlikeAll P Q S R vs vs
  | [], _ => .nil
  | v :: vs, h => by
    simp only [Val.plainAll, Bool.and_eq_true] at h
    exact .cons (Alike.of_plain v h.1) (AlikeAll.of_plain vs h.2)
end

namespace AlikeAll

theorem length {vs ws : List Val} : AlikeAll P Q S R vs ws → vs.length = ws.length
  | .nil => rfl
  | .cons _ h => by simp [h.length]

theorem append {us vs us' vs' : List Val} : AlikeAll P Q S R us us' → AlikeAll P Q S R vs vs' →
    AlikeAll P Q S R (us ++ vs) (us' ++ vs')
  | .nil, h' => h'
  | .cons h hs, h' => .cons h (hs.append h')

theorem snoc {vs ws : List Val} {v w : Val} (h : AlikeAll P Q S R vs ws) (h' : Alike P Q S R v w) :
    AlikeAll P Q S R (vs ++ [v]) (ws ++ [w]) := h.append (.cons h' .nil)

theorem reverse {vs ws : List Val} : AlikeAll P Q S R vs ws →
    AlikeAll P Q S R vs.reverse ws.reverse
  | .nil => .nil
  | .cons h hs => by simpa using hs.reverse.snoc h

end AlikeAll

/-- The same distance from the innermost name finds values alike. -/
theorem AlikeAll.lookup {x y : Name} {v : Val} : {env env' : ValEnv} →
    AlikeAll P Q S R (env.map (·.2)) (env'.map (·.2)) →
    x.index (env.map (·.1)) = y.index (env'.map (·.1)) → env.lookup x = some v →
    ∃ w, env'.lookup y = some w ∧ Alike P Q S R v w
  | [], _, _, _, h => by simp at h
  | (z, u) :: env, [], h, _, _ => by cases h
  | (z, u) :: env, (z', u') :: env', .cons hu hs, hi, h => by
    simp only [List.map_cons, Name.index, List.lookup_cons] at hi h ⊢
    by_cases hx : x = z <;> by_cases hy : y = z' <;> simp only [hx, hy, ite_true, ite_false] at hi
    · subst hx hy; simp at h ⊢; exact h ▸ hu
    · simp at hi
    · simp at hi
    · have hb : (x == z) = false := by simpa using hx
      have hb' : (y == z') = false := by simpa using hy
      simp only [hb, hb'] at h ⊢
      exact AlikeAll.lookup hs (Nat.succ.inj hi) h

/-! ## Patterns -/

/-- What the same pattern makes of values alike: nothing, no match, or names with values alike. -/
inductive Matched (P Q : Program) (S : Def → Prop) (R : Name → Prop) (xs ys : List Name) :
    Option (Option ValEnv) → Option (Option ValEnv) → Prop
  | stuck : Matched P Q S R xs ys none none
  | miss : Matched P Q S R xs ys (some none) (some none)
  | hit {bs cs : ValEnv} : bs.map (·.1) = xs → cs.map (·.1) = ys →
      AlikeAll P Q S R (bs.map (·.2)) (cs.map (·.2)) →
      Matched P Q S R xs ys (some (some bs)) (some (some cs))

/-- A function is taken by a name or `_`, and by nothing else. -/
theorem Val.view_run {v : Val} {s : Arith × ValEnv × Name × Term} (h : v.view P = some s) :
    (p : Pat) → p.run v = some (some []) ∧ p = .wild ∨ (∃ x, p = .bind x) ∨
      p.run v = none ∧ p ≠ .wild
  | .wild => by simp [Pat.run]
  | .bind x => by simp
  | .int _ | .bool _ | .unit | .con .. => by cases v <;> simp_all [Val.view, Pat.run]

mutual
theorem Pat.run_alike : (p : Pat) → {q : Pat} → {v w : Val} → p.canon = q.canon →
    Alike P Q S R v w → Matched P Q S R p.names q.names (p.run v) (q.run w)
  | .wild, q, v, w, hp, _ => by
    cases q <;> simp only [Pat.canon, reduceCtorEq] at hp
    simpa [Pat.run, Pat.names] using .hit rfl rfl .nil
  | .bind x, q, v, w, hp, h => by
    cases q <;> simp only [Pat.canon, reduceCtorEq] at hp
    simpa [Pat.run, Pat.names] using .hit (by simp) (by simp) (.cons h .nil)
  | .int k, q, v, w, hp, h => by
    cases q <;> simp only [Pat.canon, reduceCtorEq, Pat.int.injEq] at hp
    subst hp
    cases h with
    | code hv hw =>
      have h₁ : (Pat.int k).run v = none := by simpa using Val.view_run hv (.int k)
      have h₂ : (Pat.int k).run w = none := by simpa using Val.view_run hw (.int k)
      rw [h₁, h₂]; exact .stuck
    | int =>
      simp only [Pat.run, Pat.names]
      split
      · exact .hit rfl rfl .nil
      · exact .miss
    | _ => exact .stuck
  | .bool k, q, v, w, hp, h => by
    cases q <;> simp only [Pat.canon, reduceCtorEq, Pat.bool.injEq] at hp
    subst hp
    cases h with
    | code hv hw =>
      have h₁ : (Pat.bool k).run v = none := by simpa using Val.view_run hv (.bool k)
      have h₂ : (Pat.bool k).run w = none := by simpa using Val.view_run hw (.bool k)
      rw [h₁, h₂]; exact .stuck
    | bool =>
      simp only [Pat.run, Pat.names]
      split
      · exact .hit rfl rfl .nil
      · exact .miss
    | _ => exact .stuck
  | .unit, q, v, w, hp, h => by
    cases q <;> simp only [Pat.canon, reduceCtorEq] at hp
    cases h with
    | code hv hw =>
      have h₁ : Pat.unit.run v = none := by simpa using Val.view_run hv .unit
      have h₂ : Pat.unit.run w = none := by simpa using Val.view_run hw .unit
      rw [h₁, h₂]; exact .stuck
    | unit => exact .hit rfl rfl .nil
    | _ => exact .stuck
  | .con c ps, q, v, w, hp, h => by
    cases q <;> simp only [Pat.canon, reduceCtorEq, Pat.con.injEq] at hp
    next d qs =>
    obtain ⟨rfl, hps⟩ := hp
    cases h with
    | code hv hw =>
      have h₁ : (Pat.con c ps).run v = none := by simpa using Val.view_run hv (.con c ps)
      have h₂ : (Pat.con c qs).run w = none := by simpa using Val.view_run hw (.con c qs)
      rw [h₁, h₂]; exact .stuck
    | con hs =>
      simp only [Pat.run, Pat.names]
      split
      · exact Pat.runs_alike ps hps hs
      · exact .miss
    | _ => exact .stuck
theorem Pat.runs_alike : (ps : List Pat) → {qs : List Pat} → {vs ws : List Val} →
    Pat.canons ps = Pat.canons qs → AlikeAll P Q S R vs ws →
    Matched P Q S R (Pat.namesAll ps) (Pat.namesAll qs) (Pat.runs ps vs) (Pat.runs qs ws)
  | [], qs, vs, ws, hp, h => by
    cases qs <;> simp only [Pat.canons, reduceCtorEq] at hp
    cases h with
    | nil => exact .hit rfl rfl .nil
    | cons => exact .stuck
  | p :: ps, qs, vs, ws, hp, h => by
    cases qs <;> simp only [Pat.canons, reduceCtorEq, List.cons.injEq] at hp
    next q qs =>
    cases h with
    | nil => exact .stuck
    | @cons v w vs ws hv hvs =>
      simp only [Pat.runs, Pat.namesAll]
      generalize p.run v = o, q.run w = o', Pat.run_alike p hp.1 hv = hhd
      generalize Pat.runs ps vs = os, Pat.runs qs ws = os', Pat.runs_alike ps hp.2 hvs = htl
      cases hhd with
      | stuck => exact .stuck
      | miss => exact .miss
      | hit hb hc hbs =>
        cases htl with
        | stuck => exact .stuck
        | miss => exact .miss
        | hit hb' hc' hbs' =>
          exact .hit (by simp [hb, hb']) (by simp [hc, hc']) (by simpa using hbs.append hbs')
end

end Flick.Contract
