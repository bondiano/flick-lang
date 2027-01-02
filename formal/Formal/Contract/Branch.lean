import Formal.Contract.Pattern

/-!
# Branches and clauses, for an evaluator that is sound

`EvalSound ρ P ev`: whatever the program gives the unknowns, one of the paths of `ev` is that of
the run, and there the term has the value that the symbolic result stands for. The theorems here
carry it over to the choice of a branch and the arms of a `match` (`choose_sound`, `arms_sound`),
and to a clause that is assumed or shown (`assumeClauses_sound`, `goalClause_sound`).
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth Paths

def Mode.kind : Mode → Kind
  | .body => .body
  | .clause | .helper => .clause

/-- The arithmetic a mode covers. A body shows that each result is an `Int`, and a definition
under a clause does none, so there every reading is the same. -/
def Mode.Reads (a : Arith) : Mode → Prop
  | .body => a.codes
  | .clause => a = .exact
  | .helper => True

/-- On the path of `o` the job has the value that the symbolic result stands for. -/
def Gives (ρ : Rules) (P : Program) (W : World) (k : Kind) (j : Job) (o : Out) : Prop :=
  ∃ V u, W.le V ∧ At P V o.2.1 ∧ Den P V k o.1 u ∧ RunWith ρ P j u

def EvalSound (ρ : Rules) (P : Program) (ev : Eval) : Prop :=
  ∀ {t : Term} {env : Env} {m : Mode} {st : State} {cert : Cert} {W : World} {a : Arith}
    {venv : ValEnv}, m.Reads a → At P W st → DenEnv P W m.kind env venv →
    (ev t env m st cert).Hits (Gives ρ P W m.kind (.term a venv t))

/-- On the path of `n` everything known is still true. -/
def Goes (P : Program) (W : World) (n : Next) : Prop := ∃ V, W.le V ∧ At P V n.1

variable {ρ : Rules} {P : Program} {W V : World} {st : State} {k : Kind} {K : Known} {ev : Eval}

theorem Gives.mono {j j' : Job} {o : Out} (hle : W.le V)
    (hj : ∀ u, RunWith ρ P j u → RunWith ρ P j' u) (h : Gives ρ P V k j o) : Gives ρ P W k j' o :=
  let ⟨U, u, h1, h2, h3, h4⟩ := h; ⟨U, u, hle.trans h1, h2, h3, hj u h4⟩

theorem Goes.trans {n : Next} (hle : W.le V) (h : Goes P V n) : Goes P W n :=
  let ⟨U, h1, h2⟩ := h; ⟨U, hle.trans h1, h2⟩

/-- The value of a job is all that a true `Bool` says of it. -/
theorem Gives.true {j : Job} {o : Out} (h : Gives ρ P W k j o) (hj : RunWith ρ P j (.bool true)) :
    ∃ V, W.le V ∧ At P V o.2.1 ∧ Den P V k o.1 (.bool true) := by
  obtain ⟨V, u, h1, h2, h3, h4⟩ := h
  exact ⟨V, h1, h2, h4.det hj ▸ h3⟩

/-! ## Branches -/

theorem choose_sound (hev : EvalSound ρ P ev) {s : Sym} {u : Val} {t e : Term} {env : Env}
    {m : Mode} {a : Arith} {venv : ValEnv} {cert : Cert} {k : Kind} (hm : m.Reads a)
    (h : At P W st) (hd : Den P W k s u) (henv : DenEnv P W m.kind env venv) :
    (choose K ev s t e env m st cert).Hits fun o => ∃ b, u = .bool b ∧
      Gives ρ P W m.kind (.term a venv (if b then t else e)) o := by
  unfold choose
  refine .bind (.of fun f hf => formula_sound h.toKnows hd hf) fun f hf => ?_
  obtain ⟨b, rfl, hf⟩ := hf
  refine Hits.imp (Q := Gives ρ P W m.kind (.term a venv (if b then t else e))) ?_
    fun o ho => ⟨b, rfl, ho⟩
  split
  · obtain ⟨rfl, -⟩ := hf
    exact hev hm h henv
  · obtain ⟨rfl, -⟩ := hf
    exact hev hm h henv
  · split
    · cases b
      · exact .right (.bind (assume_sound K f h hf _) fun n hn => hev hm hn henv)
      · exact .left (.bind (assume_sound K f h hf _) fun n hn => hev hm hn henv)
    · exact .fail

/-- The two values are made by constructors, and `o` says whether by one. -/
def Tags (P : Program) (W : World) (k : Kind) (a b : Val) (eq : Bool) (o : Out) : Prop :=
  ∃ V, W.le V ∧ At P V o.2.1 ∧ ∃ c d us vs, a = .con c us ∧ b = .con d vs ∧
    Den P V k o.1 (.bool ((c == d) == eq))

theorem tagEq_sound (hdata : ∀ d, K.data d = P.decl? d) {eq : Bool} {u v : Sym}
    {a b : Val} : (fuel : Nat) → {W : World} → {st : State} → {cert : Cert} → At P W st →
    Den P W k u a → Den P W k v b →
    (tagEq K eq u v fuel st cert).Hits (Tags P W k a b eq)
  | 0, _, _, _, _, _, _ => .fail
  | fuel + 1, W, st, cert, h, hu, hv => by
    unfold tagEq
    have hu' := h.toKnows.head hu
    have hv' := h.toKnows.head hv
    have next : ∀ {id d args}, id < W.syms → HasTy P (W.val id) (.data d args) →
        (do let (st, cert) ← split K id d args st cert
            tagEq K eq u v fuel st cert).Hits (Tags P W k a b eq) := by
      intro id d args hid ht
      refine .bind (split_sound hdata h hid ht) fun n hn => ?_
      obtain ⟨V, hle, hat⟩ := hn
      exact (tagEq_sound hdata fuel hat (hu.grow hle) (hv.grow hle)).imp
        fun o ⟨U, h1, h2⟩ => ⟨U, hle.trans h1, h2⟩
    split
    · next hs =>
      rw [hs] at hu'
      simp only [Den] at hu'
      exact next hu'.1 (hu'.2.1 ▸ hu'.2.2)
    · next hs _ =>
      rw [hs] at hv'
      simp only [Den] at hv'
      exact next hv'.1 (hv'.2.1 ▸ hv'.2.2)
    · next h1 h2 =>
      rw [h1] at hu'
      rw [h2] at hv'
      cases a <;> simp only [Den] at hu'
      cases b <;> simp only [Den] at hv'
      obtain ⟨rfl, -⟩ := hu'
      obtain ⟨rfl, -⟩ := hv'
      exact .pure ⟨W, .refl W, h, _, _, _, _, rfl, rfl, by simp only [Den]⟩
    · exact .fail

/-- One of the arms takes the value, and the paths cover it. -/
theorem arms_sound (hev : EvalSound ρ P ev) (hdata : ∀ d, K.data d = P.decl? d) {s : Sym}
    {u : Val} {env : Env} {m : Mode} {a : Arith} {venv : ValEnv} (hm : m.Reads a) :
    (fuel : Nat) → {cases : List (Pat × Term)} → {W : World} → {st : State} → {cert : Cert} →
    At P W st → Den P W m.kind s u → DenEnv P W m.kind env venv →
    (arms K ev s env m fuel cases st cert).Hits (Gives ρ P W m.kind (.arms a venv u cases))
  | 0, _, _, _, _, _, _, _ => .fail
  | _ + 1, [], W, st, cert, h, _, _ => by
    unfold arms
    split
    · split
      · next hr => exact (refuted_sound hr h.toKnows).elim
      · exact .fail
    · exact .fail
  | fuel + 1, (p, t) :: rest, W, st, cert, h, hd, henv => by
    have again : ∀ {V : World} {st : State} {cert : Cert}, W.le V → At P V st →
        (arms K ev s env m fuel ((p, t) :: rest) st cert).Hits
          (Gives ρ P W m.kind (.arms a venv u ((p, t) :: rest))) := fun hle hat =>
      (arms_sound hev hdata hm fuel hat (hd.grow hle) (henv.grow hle)).imp
        fun o ho => ho.mono hle fun _ h => h
    unfold arms
    refine .bind (.of fun r hr => symRun_sound p h.toKnows hd hr) fun r hr => ?_
    split
    · exact (arms_sound hev hdata hm fuel h hd henv).imp
        fun o ho => ho.mono (.refl W) fun _ h => .miss hr h
    · refine .bind (split_sound hdata h hr.1 hr.2) fun n hn => ?_
      obtain ⟨V, hle, hat⟩ := hn
      exact again hle hat
    · next id args =>
      refine .bind (.of fun a ha => ha) fun ⟨vs, st'⟩ hs => ?_
      obtain ⟨hid, ht⟩ := hr
      cases hv : W.val id <;> rw [hv] at ht <;> simp only [HasTy] at ht
      obtain ⟨V, hle, hat, hds⟩ := freshAll_sound _ _ h ht.2 hs
      exact again hle (hat.refine (Nat.lt_of_lt_of_le hid hle.syms)
        ((hle.val id hid).trans (hv.trans (by rw [ht.1]))) hds)
    · next id =>
      split
      · have hs := h.setBool (id := id) hr
        cases hb : W.bool id <;> rw [hb] at hs
        · exact .right (again (.refl W) hs)
        · exact .left (again (.refl W) hs)
      · exact .fail
    · next names conds =>
      obtain ⟨hfix, hyes, hno⟩ := hr
      have hc := conj_sound hfix
      have take : allTrue W conds = true → ∀ {st : State} {cert : Cert}, At P W st →
          (ev t (extend names env) m st cert).Hits
            (Gives ρ P W m.kind (.arms a venv u ((p, t) :: rest))) := fun ht st cert h => by
        obtain ⟨bs, hbs, hdb⟩ := hyes ht
        exact (hev hm h (hdb.reverse.append henv)).imp
          fun o ho => ho.mono (.refl W) fun _ h => .hit hbs h
      split
      · next hn => rw [hn] at hc; exact take hc h
      · next f hs =>
        rw [hs] at hc
        split
        · cases ha : allTrue W conds <;> rw [ha] at hc
          · exact .right (.bind (assume_sound K f h hc _) fun n hn =>
              (arms_sound hev hdata hm fuel hn hd henv).imp
                fun o ho => ho.mono (.refl W) fun _ h => .miss (hno ha) h)
          · exact .left (.bind (assume_sound K f h hc _) fun n hn => take ha hn)
        · exact .fail

/-! ## Clauses -/

theorem assumeClause_sound (hev : EvalSound ρ P ev) {env : Env} {venv : ValEnv} (t : Term)
    {W : World} {st : State} {cert : Cert} (h : At P W st) (henv : DenEnv P W .clause env venv)
    (ht : HoldsWith ρ P venv t) : (assumeClause K ev env t st cert).Hits (Goes P W) := by
  unfold assumeClause
  split
  · next a b =>
    have ht : RunWith ρ P (.term .exact venv a) (.bool true) ∧
        RunWith ρ P (.term .exact venv b) (.bool true) := by
      cases ht with | and ht => cases ht with | ite hc hv =>
        next c =>
        cases c
        · cases hv
        · exact ⟨hc, hv⟩
    refine .bind (assumeClause_sound hev a h henv ht.1) fun n hn => ?_
    obtain ⟨V, hle, hat⟩ := hn
    exact (assumeClause_sound hev b hat (henv.grow hle) ht.2).imp fun n hn => hn.trans hle
  · refine .bind (hev (m := .clause) (a := .exact) rfl h henv) fun ⟨v, st, cert⟩ ho => ?_
    obtain ⟨V, hle, hat, hd⟩ := ho.true ht
    refine .bind (.of fun f hf => formula_sound hat.toKnows hd hf) fun f hf => ?_
    obtain ⟨b, hb, hf⟩ := hf
    simp only [Val.bool.injEq] at hb
    subst hb
    exact (assume_sound K f hat hf cert).imp fun n hn => ⟨V, hle, hn⟩

theorem assumeClauses_sound (hev : EvalSound ρ P ev) {env : Env} {venv : ValEnv} :
    (ts : List Term) → {W : World} → {st : State} → {cert : Cert} → At P W st →
    DenEnv P W .clause env venv → (∀ t ∈ ts, HoldsWith ρ P venv t) →
    (assumeClauses K ev env ts st cert).Hits (Goes P W)
  | [], W, st, cert, h, _, _ => by unfold assumeClauses; exact .pure ⟨W, .refl W, h⟩
  | t :: ts, W, st, cert, h, henv, ht => by
    unfold assumeClauses
    refine .bind (assumeClause_sound hev t h henv (ht t (by simp))) fun n hn => ?_
    obtain ⟨V, hle, hat⟩ := hn
    exact (assumeClauses_sound hev ts hat (henv.grow hle) fun t h => ht t (by simp [h])).imp
      fun n hn => hn.trans hle

/-- A goal that ends the path of a run. -/
theorem goal_of {j : Job} {p : Paths Out} (hp : p.Hits (Gives ρ P W k j))
    (hok : (do let (v, st, cert) ← p
               goal K (← Paths.of (st.formula v)) true st cert).Ok) :
    RunWith ρ P j (.bool true) := by
  obtain ⟨h1, h2⟩ := ok_bind hok
  obtain ⟨⟨v, st, cert⟩, ho, V, u, hle, hat, hd, hrun⟩ := hp h1
  obtain ⟨f, hf, hg⟩ := ok_of_bind (h2 _ ho)
  obtain ⟨b, rfl, hf⟩ := formula_sound hat.toKnows hd hf
  have := goal_sound K f hat hf.2 hg
  rw [← hf.1, this] at hrun
  exact hrun

theorem goalClause_sound (hev : EvalSound ρ P ev) {env : Env} {venv : ValEnv} {t : Term}
    {cert : Cert} (h : At P W st) (henv : DenEnv P W .clause env venv)
    (hok : (goalClause K ev env st t cert).Ok) : HoldsWith ρ P venv t :=
  goal_of (hev (m := .clause) (a := .exact) rfl h henv) hok

/-- Each goal has its part of the certificate. -/
theorem each_sound {one : Term → Cert → Paths Unit} {what : Obligation}
    {count : Nat → Nat → Obligation} {Q : Term → Prop} {ts : List Term} {cert : Cert}
    (hone : ∀ t cert, (one t cert).Ok → Q t) (hok : each one what count ts cert = .ok ()) :
    ∀ t ∈ ts, Q t := by
  unfold each at hok
  split at hok
  · simp
  · simp at hok
  · simpa using hone _ _ (ok_of_verdict hok)
  · split at hok
    · next hlen =>
      intro t ht
      obtain ⟨c, hc⟩ := exists_zip ht hlen
      exact hone t c (ok_each (ok_of_verdict hok) hc)
    · simp at hok
  · simp at hok

end Flick.Contract
