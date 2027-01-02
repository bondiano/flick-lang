import Formal.Contract.Session

/-!
# What an accepted certificate shows of the clauses

A clause computes over the integers, and a function that it names wraps. So a clause that is true
of the program may be false once the function is put in its place. The checker lets no such
clause through: under one it refuses arithmetic in a definition without a contract, and calls one
with a contract only at arguments that the contract allows. There each result is an `Int`, and
wrapping changes nothing.

`Admitted` says that of the `require` clauses of a contract: each has a value, `true` or `false`,
where those before it are true, and in the run every function that it names has only results that
are `Int`s (`Rules.strict`). `session_admitted`: it is so for each accepted contract.

A method of an instance is such a function too. An operator of `Int` is not: it is the clause's
own arithmetic.
-/

namespace Flick.Contract

open Flick.Omega Paths

/-- Whatever definition or method a term names has only results that are `Int`s. -/
@[reducible] def Rules.strict : Rules := ⟨.ranged, fun _ => .ranged⟩

theorem Rules.strict_sound : Rules.strict.Sound := ⟨rfl, fun _ _ => rfl⟩

/-- At arguments of the parameters' types each `require` has a value, if those before it are
true. -/
def Admitted (P : Program) (g : Spec) : Prop :=
  ∀ vals, HasTys P vals (g.params.map (·.2)) → ∀ before r after,
    g.requires = before ++ r :: after →
    let env := bindAll (g.params.map (·.1)) vals []
    (∀ q ∈ before, HoldsWith .strict P env q) →
    ∃ b, RunWith .strict P (.term .exact env r) (.bool b)

variable {ρ : Rules} {P : Program} {W : World} {st : State} {K : Known} {ev : Eval}

/-- A clause that the checker assumes has a value. -/
theorem assumeClause_bool (hev : EvalSound ρ P ev) {env : Env} {venv : ValEnv} (t : Term)
    {W : World} {st : State} {cert : Cert} (h : At P W st) (henv : DenEnv P W .clause env venv)
    (hok : (assumeClause K ev env t st cert).Ok) :
    ∃ b, RunWith ρ P (.term .exact venv t) (.bool b) := by
  unfold assumeClause at hok
  split at hok
  · next a b =>
    obtain ⟨h1, h2⟩ := ok_bind hok
    obtain ⟨c, ha⟩ := assumeClause_bool hev a h henv h1
    cases c with
    | false => exact ⟨false, .and (.ite ha .bool)⟩
    | true =>
      obtain ⟨n, hn, V, hle, hat⟩ := assumeClause_sound hev a h henv ha h1
      obtain ⟨c, hb⟩ := assumeClause_bool hev b hat (henv.grow hle) (h2 n hn)
      exact ⟨c, .and (.ite ha hb)⟩
  · obtain ⟨h1, h2⟩ := ok_bind hok
    obtain ⟨o, ho, V, u, hle, hat, hd, hrun⟩ := hev (m := .clause) (a := .exact) rfl h henv h1
    obtain ⟨f, hf, -⟩ := ok_of_bind (h2 _ ho)
    obtain ⟨b, rfl, -⟩ := formula_sound hat.toKnows hd hf
    exact ⟨b, hrun⟩

theorem assumeClauses_bool (hev : EvalSound ρ P ev) {env : Env} {venv : ValEnv} {r : Term}
    {after : List Term} : (before : List Term) → {W : World} → {st : State} → {cert : Cert} →
    At P W st → DenEnv P W .clause env venv → (∀ q ∈ before, HoldsWith ρ P venv q) →
    (assumeClauses K ev env (before ++ r :: after) st cert).Ok →
    ∃ b, RunWith ρ P (.term .exact venv r) (.bool b)
  | [], _, _, _, h, henv, _, hok => assumeClause_bool hev r h henv (ok_bind hok).1
  | q :: before, _, _, _, h, henv, ht, hok => by
    obtain ⟨h1, h2⟩ := ok_bind hok
    obtain ⟨n, hn, V, hle, hat⟩ := assumeClause_sound hev q h henv (ht q (by simp)) h1
    exact assumeClauses_bool hev before hat (henv.grow hle) (fun t h => ht t (by simp [h]))
      (h2 n hn)

/-- **The clauses of an accepted contract are admitted**, whatever its body and what it
ensures. -/
theorem checkFn_admitted {fuel : Nat} {g : Fn} {cert : Cert} {c : Coverage} (hK : K.Of .strict P)
    (h : checkFn K fuel g cert = .ok c) : Admitted P g.toSpec := by
  intro vals hvals before r after hreq env hbefore
  unfold checkFn at h
  obtain ⟨⟨senv, start⟩, hopen, h⟩ := bind_ok h
  obtain ⟨_, hok, -⟩ := bind_ok h
  have h1 := (ok_bind (ok_of_verdict hok)).1
  unfold opening at hopen
  obtain ⟨⟨args, st⟩, hargs, hopen⟩ := bind_ok hopen
  simp only [Except.ok.injEq, Prod.mk.injEq] at hopen
  obtain ⟨rfl, rfl⟩ := hopen
  obtain ⟨W, -, hat, hd⟩ := freshAll_sound _ vals At.start hvals hargs
  have henv : DenEnv P W .data (bindAll (g.params.map (·.1)) args []) env := .bindAll hd .nil
  rw [hreq] at h1
  exact assumeClauses_bool (eval_sound hK fuel) before hat (henv.weaken (Kind.data_le _)) hbefore h1

/-- The clauses of a function alone, as `Reading::required` has them checked: the body is `true`
and nothing is promised. -/
def Fn.required (g : Fn) : Fn := { g with result := .bool, ensures := [], body := .bool true }

/-- That is enough for the clauses of the function to be admitted. -/
theorem checkFn_required {fuel : Nat} {g : Fn} {cert : Cert} {c : Coverage} (hK : K.Of .strict P)
    (h : checkFn K fuel g.required cert = .ok c) : Admitted P g.toSpec :=
  checkFn_admitted (g := g.required) hK h

/-- **What a session accepts is admitted.** -/
theorem session_admitted {maxIndex fuel : Nat} {f : Name} {g : Fn} {c : Coverage}
    {certs : List (Name × Cert)} (h : (f, .ok c) ∈ session P maxIndex fuel [] certs)
    (hg : P.fn? f = some g) : Admitted P g.toSpec := by
  obtain ⟨K, hK, g', cert, hg', hok⟩ := session_checked Rules.strict_sound (by simp) h
  rw [hg, Option.some.injEq] at hg'
  exact hg' ▸ checkFn_admitted hK hok

end Flick.Contract
