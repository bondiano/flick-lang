import Formal.Revision.Alike
import Formal.Revision.Within

/-!
# The definitions of two programs, matched by name

A name is matched with the same name of the other program, in one of two ways: its code is the
same up to the names it binds (`SameCode`), or it is a function that was shown to give the same
results (`SameResults`). `Formal/Revision/Same.lean` shows that such programs compute values
alike. The rest of this file is about a function with a contract and the lambda of its code,
which are different values and compute the same.
-/

namespace Flick.Contract

/-- The definition of `d` in `P` is that in `Q`, up to the names it binds, and names only
definitions of `S`. A name without a definition computes nothing, so nothing is asked of it. -/
def SameCode (P Q : Program) (S : Def → Prop) (d : Def) : Prop :=
  ∀ t, P.code? d = some t → (∀ e ∈ t.refs, S e) ∧ ∃ u, Q.code? d = some u ∧ t.canon [] = u.canon []

/-- The two functions `f` take as many arguments and give results alike at those `A` allows. -/
def SameResults (P Q : Program) (S : Def → Prop) (R : Name → Prop) (A : Name → List Val → Prop)
    (f : Name) : Prop :=
  ∃ g g', P.fn? f = some g ∧ Q.fn? f = some g' ∧ g'.params.length = g.params.length ∧
    ∀ vals vals' v, AlikeAll P Q S R vals vals' → A f vals →
      Run P (.term .wraps (bindAll (g.params.map (·.1)) vals []) g.body) v →
      ∃ w, Run Q (.term .wraps (bindAll (g'.params.map (·.1)) vals' []) g'.body) w ∧
        Alike P Q S R v w

/-- Each name of `S` is matched, those of `R` by their results. -/
structure Matches (P Q : Program) (S : Def → Prop) (R : Name → Prop)
    (A : Name → List Val → Prop) : Prop where
  code : ∀ d, S d → (∀ f, d = .value f → ¬ R f) → SameCode P Q S d
  results : ∀ f, R f → SameResults P Q S R A f

/-- Jobs of the same code at values alike. -/
inductive Alike.Job (P Q : Program) (S : Def → Prop) (R : Name → Prop) :
    Contract.Job → Contract.Job → Prop
  | term {env env' : ValEnv} (t u : Term) : t.canon (env.map (·.1)) = u.canon (env'.map (·.1)) →
      (∀ d ∈ t.refs, S d) → AlikeAll P Q S R (env.map (·.2)) (env'.map (·.2)) →
      Alike.Job P Q S R (.term a env t) (.term a env' u)
  | apply : Alike P Q S R v w → Alike P Q S R u u' → Alike.Job P Q S R (.apply v u) (.apply w u')
  | arms {env env' : ValEnv} {ts us : List (Pat × Term)} : Alike P Q S R v w →
      Term.canonArms (env.map (·.1)) ts = Term.canonArms (env'.map (·.1)) us →
      (∀ d ∈ Term.refsArms ts, S d) → AlikeAll P Q S R (env.map (·.2)) (env'.map (·.2)) →
      Alike.Job P Q S R (.arms a env v ts) (.arms a env' w us)

variable {P Q : Program} {S : Def → Prop} {R : Name → Prop} {A : Name → List Val → Prop}

/-! ## A function and the lambda of its code -/

/-- The same value, or a function in place of the lambda that `Val.view` sees in it. -/
def Val.Seen (Q : Program) (w w' : Val) : Prop :=
  w = w' ∨ ∃ a env x t, w = .clo a env x t ∧ w'.view Q = some (a, env, x, t)

theorem Alike.seen {v w w' : Val} (h : Alike P Q S R v w) (hs : w.Seen Q w') :
    Alike P Q S R v w' := by
  rcases hs with rfl | ⟨a, env, x, t, rfl, hw⟩
  · exact h
  · cases h with
    | code hv hw' hc hr hs =>
      simp only [Val.view, Option.some.injEq, Prod.mk.injEq] at hw'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hw'
      exact .code hv hw hc hr hs

theorem Run.ref_seen {f : Name} {u : Term} {w : Val} {a : Arith} {env : ValEnv}
    (hu : Q.code? (.value f) = some u) (h : Run Q (.term .wraps [] u) w) :
    ∃ w', Run Q (.term a env (.ref (.value f))) w' ∧ w.Seen Q w' := by
  simp only [Program.code?] at hu
  split at hu
  · next g hg =>
    obtain rfl := Option.some.inj hu
    rcases hp : g.params with _ | ⟨p, ps⟩
    · simp only [hp, lams, List.map_nil, List.foldr_nil] at h
      exact ⟨w, .const hg hp h, .inl rfl⟩
    · refine ⟨.fn f [], .fn hg (by simp [hp]), .inr ?_⟩
      simp only [hp, lams, List.map_cons, List.foldr_cons] at h
      cases h
      exact ⟨_, _, _, _, rfl, by simp [Val.view, hg, hp, bindAll, lams]⟩
  · next hg => exact ⟨w, .value hg hu h, .inl rfl⟩

theorem Val.view_fn {f : Name} {g : Fn} {vs : List Val} {s : Arith × ValEnv × Name × Term}
    (hg : P.fn? f = some g) (h : (Val.fn f vs).view P = some s) : ∃ x rest,
      (g.params.map (·.1)).drop vs.length = x :: rest ∧
        s = (.wraps, bindAll (g.params.map (·.1)) vs [], x, lams rest g.body) := by
  simp only [Val.view, hg] at h
  split at h
  · simp at h
  · next x rest hd => exact ⟨x, rest, hd, (Option.some.inj h).symm⟩

theorem bindAll_snoc {α : Type} {x : Name} {u : α} : {xs rest : List Name} → {vs : List α} →
    xs.drop vs.length = x :: rest → bindAll xs (vs ++ [u]) [] = (x, u) :: bindAll xs vs []
  | [], _, vs, h => by simp at h
  | y :: xs, rest, [], h => by
    simp only [List.length_nil, List.drop_zero, List.cons.injEq] at h
    simp [bindAll, h.1]
  | y :: xs, rest, v :: vs, h => by
    simp only [List.length_cons, List.drop_succ_cons] at h
    have ih := bindAll_snoc (u := u) h
    simp only [bindAll, List.append_nil, List.cons_append, List.zip_cons_cons,
      List.reverse_cons] at ih ⊢
    rw [ih]; rfl

theorem drop_snoc {x : Name} {xs rest : List Name} {vs : List Val} {u : Val}
    (h : xs.drop vs.length = x :: rest) : xs.drop (vs ++ [u]).length = rest := by
  rw [List.length_append, List.length_singleton, ← List.drop_drop, h]; rfl

theorem Run.apply_seen {w u r : Val} {a : Arith} {env : ValEnv} {x : Name} {t : Term}
    (hw : w.view Q = some (a, env, x, t)) (h : Run Q (.term a ((x, u) :: env) t) r) :
    ∃ r', Run Q (.apply w u) r' ∧ r.Seen Q r' := by
  cases w <;> simp only [Val.view, reduceCtorEq] at hw
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    exact ⟨r, .beta h, .inl rfl⟩
  · next f vs =>
    split at hw
    · simp at hw
    · next g hg =>
      split at hw
      · simp at hw
      · next y rest hd =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
        have hlen := congrArg List.length hd
        simp only [List.length_drop, List.length_map, List.length_cons] at hlen
        rw [← bindAll_snoc hd] at h
        cases rest with
        | nil => exact ⟨r, .call hg (by simp at hlen; omega) h, .inl rfl⟩
        | cons z rest =>
          refine ⟨_, .more hg (by simp at hlen; omega), .inr ?_⟩
          simp only [lams, List.foldr_cons] at h
          cases h
          exact ⟨_, _, _, _, rfl, by simp only [Val.view, hg, drop_snoc hd]; rfl⟩

theorem Alike.con_left {c : Ctor} {vs : List Val} {w : Val} (h : Alike P Q S R (.con c vs) w) :
    ∃ ws, w = .con c ws ∧ AlikeAll P Q S R vs ws := by
  cases h with
  | con h => exact ⟨_, rfl, h⟩
  | code hv => simp [Val.view] at hv

end Flick.Contract
