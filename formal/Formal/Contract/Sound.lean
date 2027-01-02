import Formal.Contract.Calls

/-!
# An accepted certificate proves the contract

- `eval_sound`: for whatever the program gives the unknowns, one of the paths of the evaluator is
  that of the run. There the term has a value, and the symbolic result stands for it.
- `checkFn_sound`: so a function with an accepted certificate meets its contract, if the
  contracts the checker used are met.
- `vacuous_sound`: where the checker reports that no path reaches the body, no arguments satisfy
  the `require` clauses. It is a report of its own: such a contract is met all the same.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth Paths

variable {ρ : Rules} {P : Program} {W V : World} {st : State} {k : Kind} {K : Known} {ev : Eval}

theorem arithmetic_sound {m : Mode} {a : Arith} {f : Option Linear} {n : Int} {cert : Cert}
    (hm : m.Reads a) (h : At P W st) (hf : ∀ g, f = some g → g.eval W.int = n ∧ W.Fix g) :
    (arithmetic K m f st cert).Hits fun o => a.result n = some n ∧ At P W o.2.1 ∧
      Den P W m.kind o.1 (.int n) := by
  unfold arithmetic
  refine .bind (.of fun g hg => hf g (checked_ok hg)) fun g hg => ?_
  split
  · refine .bind (.of (Q := fun _ => inRange 32 true n) fun next hn =>
      hg.1 ▸ takeRange_sound K h.toKnows hn) fun next hn => ?_
    refine .pure ⟨?_, h, ?_⟩
    · cases a
      · simp only [Arith.result, wrap_eq_iff.mpr hn]
      · rfl
      · simp only [Arith.result, inRange_iff.mp hn, and_self, ite_true]
    · simp only [Den]; exact ⟨hg.1, hg.2, fun _ => hn⟩
  · refine .pure ⟨by rw [show a = .exact from hm]; rfl, h, ?_⟩
    simp only [Den]; exact ⟨hg.1, hg.2, by simp [Mode.kind]⟩
  · exact .fail

theorem combine_ok {f g r : Linear} (h : Linear.combine [(f, 1), (g, 1)] = some r)
    (ρ : Nat → Int) : r.eval ρ = f.eval ρ + g.eval ρ := combine_two h

theorem minus_eval {f g r : Linear} (h : minus f g = some r) (ρ : Nat → Int) :
    r.eval ρ = f.eval ρ - g.eval ρ := by
  simp only [minus, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, h⟩ := h
  rw [combine_ok h, neg_eval hn]; omega

theorem fix_two {f g r : Linear} {op : Int → Int → Int}
    (h : ∀ ρ, r.eval ρ = op (f.eval ρ) (g.eval ρ)) (hf : W.Fix f) (hg : W.Fix g) : W.Fix r :=
  fun V hV => by rw [h, h, hf V hV, hg V hV]

/-- A comparison of two forms is the comparison of their values. -/
theorem form_sound {op : Cmp} {f g : Linear} {s : Sym} {x y : Int} (h : op.form f g = some s)
    (hf : f.eval W.int = x ∧ W.Fix f) (hg : g.eval W.int = y ∧ W.Fix g) :
    Den P W k s (.bool (op.eval x y)) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  have ge : ∀ {r : Linear} {b : Bool}, W.Fix r → decide (0 ≤ r.eval W.int) = b →
      Den P W k (if r.coeffs = [] then .bool (decide (0 ≤ r.constant)) else .expr (.ge r))
        (.bool b) := by
    intro r b hr hb
    split
    · next hc => simp only [Den]; rw [← hb, eval_const hc]
    · simp only [Den]; exact ⟨hb, hr⟩
  cases op <;> simp only [Cmp.form, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  · obtain ⟨r, hr, rfl⟩ := h
    have he := minus_eval hr
    have hb : decide (r.eval W.int = 0) = decide (f.eval W.int = g.eval W.int) := by
      rw [he]; exact decide_eq_decide.mpr (by omega)
    split
    · next hc => simp only [Den, Cmp.eval]; rw [← hb, eval_const hc]
    · simp only [Den, Cmp.eval]; exact ⟨hb, fix_two he hf hg⟩
  · obtain ⟨r, hr, rfl⟩ := h
    have he := minus_eval hr
    have hb : decide (r.eval W.int = 0) = decide (f.eval W.int = g.eval W.int) := by
      rw [he]; exact decide_eq_decide.mpr (by omega)
    split
    · next hc =>
      simp only [Den, Cmp.eval, ne_eq, decide_not]; rw [← hb, eval_const hc]
    · simp only [Den, Cmp.eval, ne_eq, decide_not]
      exact ⟨by simp only [Formula.eval, hb], fix_two he hf hg⟩
  · obtain ⟨d, hd, r, hr, rfl⟩ := h
    have he : ∀ ρ, r.eval ρ = g.eval ρ - f.eval ρ + -1 := fun ρ => by
      rw [addConst_eval hr, minus_eval hd]
    exact ge (fix_two (op := fun a b => b - a + -1) he hf hg)
      (by rw [he]; exact decide_eq_decide.mpr (by omega))
  · obtain ⟨r, hr, rfl⟩ := h
    have he := minus_eval hr
    exact ge (fix_two (op := fun a b => b - a) he hf hg)
      (by rw [he]; exact decide_eq_decide.mpr (by omega))
  · obtain ⟨d, hd, r, hr, rfl⟩ := h
    have he : ∀ ρ, r.eval ρ = f.eval ρ - g.eval ρ + -1 := fun ρ => by
      rw [addConst_eval hr, minus_eval hd]
    exact ge (fix_two (op := fun a b => a - b + -1) he hf hg)
      (by rw [he]; exact decide_eq_decide.mpr (by omega))
  · obtain ⟨r, hr, rfl⟩ := h
    have he := minus_eval hr
    exact ge (fix_two he hf hg) (by rw [he]; exact decide_eq_decide.mpr (by omega))

/-! ## The evaluator -/

theorem define_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {d : Def} {m : Mode} {a : Arith}
    {cert : Cert} (hm : m.Reads a) (h : At P W st) :
    (define K ev d m st cert).Hits fun o => ∃ t, P.def? d = some t ∧
      Gives ρ P W m.kind (.term a [] t) o := by
  unfold define
  rw [hK.defs]
  split
  · next t ht => exact (hev hm h .nil).imp fun o ho => ⟨t, ht, ho⟩
  · exact .fail

/-- The code of a name, checked as that of a helper where a clause names it. -/
theorem helper_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {d : Def} {m : Mode} {a : Arith}
    {cert : Cert} (hm : m.Reads a) (h : At P W st) :
    (define K ev d m.under st cert).Hits fun o => ∃ t, P.def? d = some t ∧
      Gives ρ P W m.kind (.term (ρ.under a) [] t) o := by
  have hkind : m.under.kind = m.kind := by cases m <;> rfl
  rw [← hkind]
  refine define_sound hK hev ?_ h
  cases m
  · exact hK.rules.under a hm
  all_goals trivial

theorem unfold_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) {fuel : Nat} {d : Def} {m : Mode}
    {a : Arith} {venv : ValEnv} {cert : Cert} (hm : m.Reads a) (h : At P W st) :
    (unfold K ev fuel d m st cert).Hits (Gives ρ P W m.kind (.term a venv (.ref d))) := by
  unfold unfold
  split
  · exact (define_sound hK hev hm h).imp
      fun o ⟨t, ht, ho⟩ => ho.mono (.refl W) fun _ h => .operator ht h
  · exact (helper_sound hK hev hm h).imp
      fun o ⟨t, ht, ho⟩ => ho.mono (.refl W) fun _ h => .method ht h
  · next f =>
    split
    · next g hg =>
      obtain ⟨G, hG, rfl, -⟩ := hK.spec _ _ hg
      split
      · next hnil =>
        refine (call_sound hK hev fuel (m := m) (args := []) (vals := []) (cert := cert) hg hG h
          (by simp only [Dens])).imp fun o ho => ho.mono (.refl W) fun _ h => .const hG hnil ?_
        simpa [bindAll] using h
      · next hne =>
        exact .pure ⟨W, .fn f [], .refl W, h, by simp only [Den, Dens]; exact ⟨trivial, trivial⟩,
          .fn hG hne⟩
    · split
      · exact .fail
      · next hc =>
        exact (helper_sound hK hev hm h).imp fun o ⟨t, ht, ho⟩ => ho.mono (.refl W) fun _ h =>
          .value (hK.contracted f (by simpa using hc)) ht h

/-- One more step of the evaluator. -/
theorem evalWith_sound (hK : K.Of ρ P) (hev : EvalSound ρ P ev) (fuel : Nat) :
    EvalSound ρ P (evalWith K ev fuel) := by
  intro t env m st cert W a venv hm h henv
  have here : ∀ {s : Sym} {v : Val}, Den P W m.kind s v → RunWith ρ P (.term a venv t) v →
      (Pure.pure (s, st, cert) : Paths Out).Hits (Gives ρ P W m.kind (.term a venv t)) :=
    fun hd hr => .pure ⟨W, _, .refl W, h, hd, hr⟩
  have sub : ∀ {β : Type} {s : Term} {next : Out → Paths β} {R : β → Prop},
      (∀ o V u, W.le V → At P V o.2.1 → Den P V m.kind o.1 u → RunWith ρ P (.term a venv s) u →
        (next o).Hits R) → (ev s env m st cert >>= next).Hits R := fun hn =>
    .bind (hev hm h henv) fun o ⟨V, u, h1, h2, h3, h4⟩ => hn o V u h1 h2 h3 h4
  have two : ∀ {β : Type} {s t : Term} {next : Out → Out → Paths β} {R : β → Prop},
      (∀ o o' V u v, W.le V → At P V o'.2.1 → Den P V m.kind o.1 u → Den P V m.kind o'.1 v →
        RunWith ρ P (.term a venv s) u → RunWith ρ P (.term a venv t) v → (next o o').Hits R) →
      (ev s env m st cert >>= fun o => ev t env m o.2.1 o.2.2 >>= next o).Hits R := fun hn =>
    sub fun o V u hle hat hd hr => .bind (hev hm hat (henv.grow hle))
      fun o' ⟨U, v, h1, h2, h3, h4⟩ =>
        hn o o' U u v (hle.trans h1) h2 (hd.grow h1) h3 hr h4
  unfold evalWith
  split
  · split
    · next hx =>
      obtain ⟨u, hu, hd⟩ := henv.lookup hx
      exact here hd (.var hu)
    · exact .fail
  · split
    · exact .fail
    · next n hn =>
      refine here ?_ .int
      simp only [Den]
      refine ⟨by simp [Linear.eval, sum], fix_const rfl, fun hr => ?_⟩
      cases m <;> simp only [Mode.kind, Bool.false_eq_true] at hr
      exact inRange_iff.mpr (by simpa using hn)
  · exact here (by simp only [Den]) .bool
  · exact here (by simp only [Den]) .unit
  · exact here (by simp only [Den, Dens]; exact ⟨trivial, trivial⟩) .con
  · refine here ?_ .lam
    simp only [Den]
    refine ⟨trivial, trivial, fun hs hh => ?_, fun hr => ?_, henv⟩
    · cases m <;> simp [Mode.kind] at hs hh
      exact hm
    · cases m <;> simp [Mode.kind] at hr
      exact hm
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd hf) fun f ⟨x, hx, hf, hfix, _⟩ => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd' hf) fun g ⟨y, hy, hg, hgix, _⟩ => ?_
    subst hx hy
    refine (arithmetic_sound (a := a) (n := x + y) hm hat fun r hr => ?_).imp
      fun o ⟨h1, h2, h3⟩ => ⟨V, _, hle, h2, h3, .add hr hr' h1⟩
    have he := combine_ok hr
    exact ⟨by rw [he, hf, hg], fix_two he hfix hgix⟩
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd hf) fun f ⟨x, hx, hf, hfix, _⟩ => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd' hf) fun g ⟨y, hy, hg, hgix, _⟩ => ?_
    subst hx hy
    refine (arithmetic_sound (a := a) (n := x - y) hm hat fun r hr => ?_).imp
      fun o ⟨h1, h2, h3⟩ => ⟨V, _, hle, h2, h3, .sub hr hr' h1⟩
    have he := minus_eval hr
    exact ⟨by rw [he, hf, hg], fix_two he hfix hgix⟩
  · refine sub fun o V u hle hat hd hr => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd hf) fun f ⟨x, hx, hf, hfix, _⟩ => ?_
    subst hx
    refine (arithmetic_sound (a := a) (n := -x) hm hat fun r hr => ?_).imp
      fun o ⟨h1, h2, h3⟩ => ⟨V, _, hle, h2, h3, .neg hr h1⟩
    have he := neg_eval hr
    exact ⟨by rw [he, hf], Fix.of_eval he hfix⟩
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd hf) fun f ⟨x, hx, hf, hfix, _⟩ => ?_
    refine .bind (.of fun f hf => int_sound hat.toKnows hd' hf) fun g ⟨y, hy, hg, hgix, _⟩ => ?_
    subst hx hy
    refine .bind (.of fun s hs => form_sound (P := P) (k := m.kind) (checked_ok hs)
      ⟨hf, hfix⟩ ⟨hg, hgix⟩) fun s hs => ?_
    exact .pure ⟨V, _, hle, hat, hs, .cmp hr hr'⟩
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    refine .bind (.of fun f hf => formula_sound hat.toKnows hd hf) fun f ⟨x, hx, hf⟩ => ?_
    refine .bind (.of fun f hf => formula_sound hat.toKnows hd' hf) fun g ⟨y, hy, hg⟩ => ?_
    subst hx hy
    exact .pure ⟨V, _, hle, hat, .ofFormula (hf.mkEq hg), .boolEq hr hr'⟩
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    refine (tagEq_sound hK.data fuel hat hd hd').imp
      fun o ⟨U, h1, h2, c, d, us, vs, hu, hv, h3⟩ => ?_
    subst hu hv
    exact ⟨U, _, hle.trans h1, h2, h3, .tagEq hr hr'⟩
  · refine sub fun o V u hle hat hd hr => ?_
    refine .bind (.of fun f hf => formula_sound hat.toKnows hd hf) fun f ⟨x, hx, hf⟩ => ?_
    subst hx
    exact .pure ⟨V, _, hle, hat, .ofFormula hf.mkNot, .not hr⟩
  · refine sub fun o V u hle hat hd hr => ?_
    refine (choose_sound hev hm hat hd (henv.grow hle)).imp fun o ⟨b, hb, ho⟩ => ?_
    subst hb
    exact ho.mono hle fun _ h => .and (.ite hr h)
  · refine sub fun o V u hle hat hd hr => ?_
    refine (choose_sound hev hm hat hd (henv.grow hle)).imp fun o ⟨b, hb, ho⟩ => ?_
    subst hb
    exact ho.mono hle fun _ h => .or (.ite hr h)
  · refine sub fun o V u hle hat hd hr => ?_
    refine (choose_sound hev hm hat hd (henv.grow hle)).imp fun o ⟨b, hb, ho⟩ => ?_
    subst hb
    exact ho.mono hle fun _ h => .ite hr h
  · refine sub fun o V u hle hat hd hr => ?_
    refine (hev hm hat (by simp only [DenEnv]; exact ⟨trivial, hd, henv.grow hle⟩)).imp
      fun o ho => ho.mono hle fun _ h => .bind hr h
  · refine sub fun o V u hle hat hd hr => ?_
    exact (arms_sound hev hK.data hm fuel hat hd (henv.grow hle)).imp
      fun o ho => ho.mono hle fun _ h => .case hr h
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    exact (apply_sound hK hev (call_sound hK hev fuel) hat hd hd').imp
      fun o ho => ho.mono hle fun _ h => .app hr hr' h
  · refine two fun o o' V u v hle hat hd hd' hr hr' => ?_
    exact (apply_sound hK hev (call_sound hK hev fuel) hat hd' hd).imp
      fun o ho => ho.mono hle fun _ h => .app hr' hr h
  · exact unfold_sound hK hev hm h

/-- **The evaluator is sound**, whatever its fuel. -/
theorem eval_sound (hK : K.Of ρ P) : (fuel : Nat) → EvalSound ρ P (eval K fuel)
  | 0 => fun _ _ _ => .fail
  | fuel + 1 => evalWith_sound hK (eval_sound hK fuel) fuel

theorem At.start : At P ⟨0, 0, fun _ => 0, fun _ => .unit⟩ {} where
  facts := by simp
  bools := by simp
  refined := by simp
  vars := rfl
  syms := rfl

/-- Arguments that satisfy the clauses are on one of the paths to the body. -/
theorem opening_sound {fuel : Nat} {g : Spec} {cert : Cert} {env : Env} {start : Paths Next}
    {vals : List Val} (hK : K.Of ρ P) (h : opening K fuel g cert = .ok (env, start))
    (hvals : HasTys P vals (g.params.map (·.2)))
    (hreq : ∀ r ∈ g.requires, HoldsWith ρ P (bindAll (g.params.map (·.1)) vals []) r) :
    start.Hits fun n => ∃ W, At P W n.1 ∧
      DenEnv P W .data env (bindAll (g.params.map (·.1)) vals []) := by
  unfold opening at h
  obtain ⟨⟨args, st⟩, hargs, h⟩ := bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨W, -, hat, hd⟩ := freshAll_sound _ vals At.start hvals hargs
  have henv : DenEnv P W .data (bindAll (g.params.map (·.1)) args [])
      (bindAll (g.params.map (·.1)) vals []) := .bindAll hd .nil
  exact (assumeClauses_sound (eval_sound hK fuel) g.requires hat
    (henv.weaken (Kind.data_le _)) hreq).imp fun n ⟨V, hle, hat⟩ => ⟨V, hat, henv.grow hle⟩

theorem closing_sound {fuel : Nat} {g : Fn} {env : Env} {venv : ValEnv} {n : Next} (hK : K.Of ρ P)
    (hat : At P W n.1) (henv : DenEnv P W .data env venv) (hok : (closing K fuel g env n).Ok) :
    ∃ v, RunWith ρ P (.term ρ.code venv g.body) v ∧ HasTy P v g.result ∧
      ∀ e ∈ g.ensures, HoldsOfWith ρ P venv v e := by
  have hev : EvalSound ρ P (eval K fuel) := eval_sound hK fuel
  unfold closing at hok
  obtain ⟨h1, h⟩ := ok_bind hok
  obtain ⟨⟨s, st, cert⟩, ho, U, v, hle, hat, hv, hrun⟩ :=
    hev (m := .body) (a := ρ.code) hK.rules.code hat (henv.weaken (Kind.data_le _)) h1
  have h := h _ ho
  dsimp only at h hv
  split at h
  · exact (not_ok_fail h).elim
  · next hesc =>
    split at h
    · exact (not_ok_fail h).elim
    · next hfit =>
      have hv := Den.outside (l := .data) s v hv (by simpa using hesc) (by simp [Mode.kind])
      refine ⟨v, hrun, Den.hasTy hK.data rfl s v _ hv (by simpa using hfit), ?_⟩
      obtain ⟨_, h⟩ := of_ok h
      exact each_sound (fun t cert hok => goalResult_sound hK hev (call_sound hK hev fuel) hat
        ((henv.weaken (Kind.data_le _)).grow hle) (hv.weaken (Kind.data_le _)) hok) h

/-- **An accepted certificate proves the contract**, if the contracts it uses are met. -/
theorem checkFn_sound {fuel : Nat} {g : Fn} {cert : Cert} {c : Coverage} (hK : K.Of ρ P)
    (h : checkFn K fuel g cert = .ok c) : MeetsWith ρ P g := by
  intro vals hvals env hreq
  unfold checkFn at h
  obtain ⟨⟨env, start⟩, hopen, h⟩ := bind_ok h
  obtain ⟨_, hok, -⟩ := bind_ok h
  obtain ⟨h1, h2⟩ := ok_bind (ok_of_verdict hok)
  obtain ⟨n, hn, W, hat, henv⟩ := opening_sound hK hopen hvals hreq h1
  exact closing_sound hK hat henv (h2 n hn)

/-- **A contract reported as vacuous is so**: no arguments of the parameters' types satisfy it. -/
theorem vacuous_sound {fuel : Nat} {g : Fn} {cert : Cert} (hK : K.Of ρ P)
    (h : checkFn K fuel g cert = .ok .vacuous) {vals : List Val}
    (hvals : HasTys P vals (g.params.map (·.2))) :
    ¬ ∀ r ∈ g.requires, HoldsWith ρ P (bindAll (g.params.map (·.1)) vals []) r := by
  intro hreq
  unfold checkFn at h
  obtain ⟨⟨env, start⟩, hopen, h⟩ := bind_ok h
  obtain ⟨_, hok, hc⟩ := bind_ok h
  obtain ⟨h1, -⟩ := ok_bind (ok_of_verdict hok)
  obtain ⟨n, hn, -⟩ := opening_sound hK hopen hvals hreq h1
  cases start with
  | nil => exact nomatch hn
  | cons => simp at hc

end Flick.Contract
