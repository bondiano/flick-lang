import Formal.Revision.Apart
import Formal.Revision.Body
import Formal.Revision.Premise

/-!
# The statements about two contracts

`domainStatement` asks that the new `require` clauses are true where the old ones are, and
`guaranteeStatement` that a result with the new `ensure` clauses has the old ones. The result is
one more parameter there, so nothing is said of either body. As in `implication.rs`, the revision
of the clauses to show gives the parameters, and its data types come first. An accepted statement
shows **domain** (`domain_of_statement`), with each clause read over the integers. For
**guarantee** see `Formal/Revision/Guarantee.lean`.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-! ## The clauses of a contract -/

/-- The `require` clauses, each a claim about the arguments. -/
def Revised.needs (R : Revised) : List Claim :=
  R.fn.requires.map (Claim.mk R R.clauseRen R.params)

/-- An `ensure` clause applied to the parameter `r`, which stands for the result. -/
def ofResult (r : Name) (e : Term) : Term := .app e (.var r) false

/-- The `ensure` clauses, each a claim about the arguments and the result `r`. -/
def Revised.gives (R : Revised) (r : Name) : List Claim :=
  (R.fn.ensures.map (ofResult r)).map (Claim.mk R R.ren (R.params ++ [(r, R.fn.result.atInt)]))

/-- The name `r` is free for the result. In Rust it is `_N` for `N` parameters. -/
def Revised.Free (R : Revised) (r : Name) : Prop :=
  r ∉ R.names ++ R.asked ∧ ∀ e ∈ R.fn.ensures, r ∉ e.vars

instance (R : Revised) (r : Name) : Decidable (R.Free r) := inferInstanceAs (Decidable (_ ∧ _))

/-- The types of the parameters, and that of the result behind them. -/
def Revised.withResult (R : Revised) : List Ty := R.fn.params.map (·.2) ++ [R.fn.result]

/-- The statement, or `none` where there is nothing to show or a name is left open. The clauses
bring the declarations of their data types, and the first one to show comes first. -/
def asked (ps : List (Name × Ty)) (assumed shown : List Claim) : Option (Program × Fn) :=
  match shown with
  | [] => none
  | first :: _ =>
    if (assumed ++ shown).all fun c => (c.side.close c.ren c.term).refs.isEmpty then
      some (declaring (first.part :: (assumed ++ shown).map Claim.part), question ps assumed shown)
    else none

/-- **domain** as a contract over the closed clauses, with the parameters of the new function. -/
def domainStatement (old new : Revised) : Option (Program × Fn) :=
  asked (new.asked.zip (Ty.atInts (new.fn.params.map (·.2)))) old.needs new.needs

/-- **guarantee** as a contract over the closed clauses, with the parameters of the old function
and the result `r`. -/
def guaranteeStatement (r : Name) (old new : Revised) : Option (Program × Fn) :=
  asked ((old.asked ++ [r]).zip (Ty.atInts old.withResult)) (old.needs ++ new.gives r) (old.gives r)

/-- The new `require` clauses, to be admitted where the old ones are true. -/
def Revised.needsUnder (new old : Revised) : Fn := premised new.fn.params old.needs new.fn.requires

/-- The `ensure` clauses of a revision for any result `r`, to be admitted where `assumed` is
true. -/
def Revised.givesUnder (R : Revised) (r : Name) (assumed : List Claim) : Fn :=
  premised (R.fn.params ++ [(r, R.fn.result)]) assumed (R.fn.ensures.map (ofResult r))

variable {S : Program} {old new : Revised}

/-! ## The result as a parameter -/

/-- A clause is as true in one place as in another where the names it looks up hold the same. -/
theorem HoldsOfWith.agree {P : Program} {env env' : ValEnv} {v : Val} {e : Term}
    (h : HoldsOf P env v e) (hs : ∀ x ∈ e.vars, env.lookup x = env'.lookup x) :
    HoldsOf P env' v e := by
  obtain ⟨f, hf, h⟩ := h
  have hfits := Change.args_fits (P := P) (stand := id) (ρ := .program) (.inl rfl)
    fun _ => .inl rfl
  have hr : ∀ v, Image P (.args id) .wraps v v := Image.refl rfl rfl fun _ => .inl rfl
  obtain ⟨g, hg, hi⟩ := RunWith.carry hfits hf (.term (b := .exact) (.inl rfl)
    (fun x hx v hv => ⟨v, hs x hx ▸ hv, hr v⟩) (.refl rfl rfl e))
  obtain ⟨w, hw, hi'⟩ := RunWith.carry hfits h (.apply hi (hr v))
  exact ⟨g, hg, hi'.bool_eq ▸ hw⟩

theorem bindAll_append {xs : List Name} {vs : List Val} {r : Name} {v : Val}
    (h : xs.length = vs.length) :
    bindAll (xs ++ [r]) (vs ++ [v]) [] = (r, v) :: bindAll xs vs [] := by
  simp [bindAll, List.zip_append h]

/-- The claim about the arguments and the result is that the result has what is promised. -/
theorem gives_holds {R : Revised} {r : Name} {e : Term} {vals : List Val} {v : Val}
    (hl : R.names.length = vals.length) (hr : r ∉ e.vars) {ren : Name → Name} {t : Ty} :
    (Claim.mk R ren (R.params ++ [(r, t)]) (ofResult r e)).Holds .program (vals ++ [v]) ↔
      HoldsOf R.program (R.fn.env vals) v e := by
  have hs : ∀ x ∈ e.vars, List.lookup x (R.fn.env vals) =
      List.lookup x ((r, v) :: bindAll R.names vals []) := fun x hx => by
    rw [List.lookup_cons, show (x == r) = false by simpa using fun h : x = r => hr (h ▸ hx)]; rfl
  simp only [Claim.Holds, Claim.names, List.map_append, R.params_names, List.map_cons, List.map_nil,
    HoldsWith, bindAll_append hl, ofResult]
  constructor
  · intro h
    cases h with | app hf hv h =>
    cases hv with | var hv =>
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hv
    subst hv
    exact HoldsOfWith.agree ⟨_, hf, h⟩ fun x hx => (hs x hx).symm
  · intro h
    obtain ⟨f, hf, h⟩ := h.agree hs
    exact .app hf (.var (by simp)) h

theorem HasTys.snoc {P : Program} {v : Val} {t : Ty} (hv : HasTy P v t) : {vs : List Val} →
    {ts : List Ty} → HasTys P vs ts → HasTys P (vs ++ [v]) (ts ++ [t])
  | [], [], _ => ⟨hv, trivial⟩
  | _ :: _, _ :: _, h => ⟨h.1, HasTys.snoc hv h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Ty.atInts_snoc {t : Ty} : (ts : List Ty) → Ty.atInts (ts ++ [t]) = Ty.atInts ts ++ [t.atInt]
  | [] => rfl
  | u :: ts => by simp [Ty.atInts, Ty.atInts_snoc ts]

theorem Ty.datasAll_snoc {t : Ty} : (ts : List Ty) →
    Ty.datasAll (ts ++ [t]) = Ty.datasAll ts ++ t.datas
  | [] => by simp [Ty.datasAll]
  | u :: ts => by simp [Ty.datasAll, Ty.datasAll_snoc ts]

/-! ## The statements -/

theorem asked_eq {ps : List (Name × Ty)} {assumed shown : List Claim} {s : Fn}
    (h : asked ps assumed shown = some (S, s)) :
    (∃ first ∈ shown, S = declaring (first.part :: (assumed ++ shown).map Claim.part)) ∧
      s = question ps assumed shown ∧
      ∀ c ∈ assumed ++ shown, (c.side.close c.ren c.term).refs = [] := by
  unfold asked at h
  split at h
  · simp at h
  · next first _ =>
    split at h
    · next hrefs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨⟨first, .head _, h.1.symm⟩, h.2.symm, fun c hc =>
        List.isEmpty_iff.mp (List.all_eq_true.mp hrefs c hc)⟩
    · simp at h

/-- What holds of each member of two lists, the second behind the first. -/
theorem forall_split {α : Type} {p : List α → α → Prop} {l l' : List α}
    (h : ∀ before x after, l = before ++ x :: after → p before x)
    (h' : ∀ before x after, l' = before ++ x :: after → p (l ++ before) x) :
    ∀ before x after, l ++ l' = before ++ x :: after → p before x := by
  intro before x after heq
  rcases List.append_eq_append_iff.mp heq with ⟨k, rfl, hl⟩ | ⟨k, rfl, hl⟩
  · exact h' k x after hl
  · rcases k with _ | ⟨y, k⟩
    · simpa using h' [] x after (by simpa using hl.symm)
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      exact h before x k rfl

/-- A claim fits arguments with a place for each part that the checker does not look into, if its
statement keeps the names of the types they are of. -/
theorem Claim.Fits.of_keeps {c : Claim} {m : (Val → Val) → List Val} {T : Name → Prop}
    (hinj : ∀ d e, c.ren d = c.ren e → d = e) (hT : ∀ d, T d → c.ren d = d)
    (hrefs : (c.side.close c.ren c.term).refs = [])
    (h : ∀ {C : Change} {code : Arith}, C.Keeps T → Images c.side.program C code
      ((m .standIn).take c.names.length) ((m C.stand).take c.names.length)) : c.Fits m where
  inj := hinj
  refs := hrefs
  image {C code} hC := h (by
    refine ⟨fun n => ?_, fun d k n hd => ?_⟩ <;> rcases hC with h | h <;> simp [h, Ctor.ren]
    exact hT d hd)

theorem Revised.needs_part {R : Revised} {c : Claim} (hc : c ∈ R.needs) :
    c.part = (R.clauseRen, R.program) := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc; rfl

theorem Revised.gives_part {R : Revised} {r : Name} {c : Claim} (hc : c ∈ R.gives r) :
    c.part = (R.ren, R.program) := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc; rfl

theorem Comparable.length_names {old new : Revised} (hT : Comparable old new) :
    new.names.length = old.names.length := by simpa [Revised.names] using hT.length

theorem Revised.params_length (R : Revised) : R.params.length = R.names.length := by
  simp [params, names]

/-- The new `require` clauses are decided at the stand-ins `m` puts in, where the old ones are true
of them. -/
def NeedsDecided (old new : Revised) (m : (Val → Val) → List Val) : Prop :=
  ∀ before c after, new.needs = before ++ c :: after →
    (∀ q ∈ old.needs ++ before, q.Holds .strict (m .standIn)) → c.Decided (m .standIn)

private theorem domain_of_decided {s : Fn} (hT : Comparable old new)
    (hadm : Admitted old.program old.fn.toSpec)
    (hdecided : ∀ m : (Val → Val) → List Val,
      HasTys new.program (m .standIn) (new.fn.params.map (·.2)) → (∀ c ∈ old.needs, c.Fits m) →
      NeedsDecided old new m)
    (hst : domainStatement old new = some (S, s)) (hs : Meets S s) :
    Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec := by
  intro vals hallows
  obtain ⟨⟨first, hfirst, hS⟩, rfl, hrefs⟩ := asked_eq hst
  rw [Revised.needs_part hfirst] at hS
  -- the statement has the data types of the new revision, so the values are looked at there
  have hdatas : ∀ d ∈ Ty.datasAll (new.fn.params.map (·.2)),
      Reached old.program (old.fn.params.map (·.2)) d := fun d hd => .named (by
    rwa [← Ty.datasAll_erases, hT.params, Ty.datasAll_erases])
  have htys := HasTys.same hT.sameParams _ _ hT.params (fun _ h => .named h) hallows.1
  obtain ⟨m, hm⟩ := HasTys.marked (S := S) (hS ▸ declaring_shares hT.apartClauses'
    hT.sharedClauses' hT.sameParams.symm.fields) vals _ hdatas htys
  have hln : ∀ R : Revised, (R.fn.params.map (·.2)).length = R.names.length := fun R => by
    simp [Revised.names]
  have hty' := hm.typed Val.standIn
  have hty := HasTys.same hT.sameParams.symm _ _ hT.params.symm hdatas hty'
  have hfit : ∀ c ∈ old.needs ++ new.needs, c.Fits m := by
    intro c hc
    have hr := hrefs c hc
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    · exact .of_keeps hT.apartClauses hT.sharedClauses hr fun hC => (hm.image hC).take _
    · exact .of_keeps hT.apartClauses' hT.sharedClauses' hr fun hC => (hm.image hC).take _
  have hl : new.asked.length = (Ty.atInts (new.fn.params.map (·.2))).length := by
    rw [Ty.atInts_length, hln, hT.asked'.length]
  have hnames : ∀ c ∈ old.needs ++ new.needs, c.params.length ≤
      (new.asked.zip (Ty.atInts (new.fn.params.map (·.2)))).length := by
    intro c hc
    rw [List.length_zip, ← hl, Nat.min_self, hT.asked'.length]
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    · exact Nat.le_of_eq (old.params_length.trans hT.length_names.symm)
    · exact Nat.le_of_eq new.params_length
  have hdecided := forall_split (l := old.needs) (l' := new.needs)
    (p := fun (before : List Claim) (c : Claim) =>
      (∀ q ∈ before, q.Holds .strict (m .standIn)) → c.Decided (m .standIn))
    (fun before c after heq => hadm.decided_alone (by
      rw [List.take_of_length_le (Nat.le_of_eq (hty.length.trans (hln old)))]; exact hty) heq)
    (hdecided m hty' fun c hc => hfit c (List.mem_append_left _ hc))
  have hshown := claims_follow hs (by
      rw [List.map_fst_zip (Nat.le_of_eq hl)]; exact hT.asked'.nodup) hnames (by
      rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]
      exact hm.ints (Choice.const (n := 0) (by decide)) (Ty.atInts_is _)) hfit hdecided (by
      rw [hm.same]
      intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      simp only [Claim.Holds, Claim.names, old.params_names]
      exact hallows.2 t ht)
  refine ⟨htys, fun t ht => ?_⟩
  have := hshown _ (List.mem_map_of_mem ht)
  simp only [hm.same, Claim.Holds, Claim.names, new.params_names] at this
  exact this

/-- **An accepted statement shows domain**, for clauses over the integers. `hadm` and `hadm'` are
what the checker shows of the clauses of each contract alone. -/
theorem domain_of_statement {s : Fn} (hT : Comparable old new)
    (hadm : Admitted old.program old.fn.toSpec) (hadm' : Admitted new.program new.fn.toSpec)
    (hst : domainStatement old new = some (S, s)) (hs : Meets S s) :
    Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec :=
  domain_of_decided hT hadm (fun m hty _ before c after heq hb => hadm'.decided_alone (by
      rw [List.take_of_length_le (by rw [hty.length]; simp [Revised.names])]; exact hty) heq
    fun q hq => hb q (List.mem_append_right _ hq)) hst hs

/-! ## The names of data types -/

/-- The names that data types get in a statement are those of no other type. One that keeps its
name is in the type of the functions, so that both revisions declare it the same way. -/
structure Separate (old new : Revised) : Prop where
  clauses : ∀ d, old.program.decl? d ≠ none → Reached old.program (old.fn.params.map (·.2)) d ∨
    ¬ old.Names (old.clauseRen d) ∧ ¬ new.Names (old.clauseRen d)
  result : ∀ d, new.program.decl? d ≠ none → Reached old.program old.types d ∨
    ¬ old.Names (new.ren d)

/-- **The clauses that are assumed of the old revision do not get in the way of the new one**, -/
theorem Separate.apart_new (hT : Comparable old new) (h : Separate old new) :
    new.Apart old.needs := by
  intro d hd hnone
  refine Option.eq_none_iff_forall_ne_some.mpr fun decl hdecl => ?_
  obtain ⟨p, hp, e, _, rfl, he, -⟩ := of_lookup_joined (fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    rw [Revised.needs_part hc]; exact hT.apartClauses) hdecl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  rw [Revised.needs_part hc] at he hd hnone
  dsimp only at he hd hnone
  rcases h.clauses e (by simp [show old.program.decl? e = _ from he]) with hr | hn
  · obtain ⟨_, h, -⟩ := (hT.decl e hr.param).left he
    rw [show old.clauseRen e = e from hT.sharedClauses e hr, h] at hnone
    simp at hnone
  · exact hn.2 hd

/-- **nor do these and the promises of the new one in that of the old one.** -/
theorem Separate.apart_old (hT : Comparable old new) (h : Separate old new) {r : Name} :
    old.Apart (old.needs ++ new.gives r) := by
  intro d hd hnone
  refine Option.eq_none_iff_forall_ne_some.mpr fun decl hdecl => ?_
  have hpart : ∀ p ∈ (old.needs ++ new.gives r).map Claim.part,
      p = (old.clauseRen, old.program) ∨ p = (new.ren, new.program) := fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_append.mp hc).imp Revised.needs_part Revised.gives_part
  obtain ⟨p, hp, e, _, rfl, he, -⟩ := of_lookup_joined (fun p hp => by
    rcases hpart p hp with rfl | rfl
    · exact hT.apartClauses
    · exact hT.apart') hdecl
  rcases hpart p hp with rfl | rfl <;> dsimp only at he hd hnone
  · rcases h.clauses e (by simp [show old.program.decl? e = _ from he]) with hr | hn
    · rw [show old.clauseRen e = e from hT.sharedClauses e hr,
        show old.program.decl? e = _ from he] at hnone
      simp at hnone
    · exact hn.1 hd
  · rcases h.result e (by simp [show new.program.decl? e = _ from he]) with hr | hn
    · obtain ⟨_, h, -⟩ := (hT.decl e hr).right he
      rw [show new.ren e = e from hT.shared' e hr, h] at hnone
      simp at hnone
    · exact hn hd

/-- **domain is shown too** where the new clauses are admitted only under the old ones, as those of
a contract may be that its function does not keep. -/
theorem domain_of_premised {s : Fn} (hT : Comparable old new) (hsep : Separate old new)
    (hadm : Admitted old.program old.fn.toSpec)
    (hadm' : Admitted (new.program.assuming old.needs) (new.needsUnder old).toSpec)
    (hst : domainStatement old new = some (S, s)) (hs : Meets S s) :
    Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec :=
  have hnew := hsep.apart_new hT
  domain_of_decided hT hadm (fun m hty hfit before c after heq hb => hadm'.decided hT.names'
    new.params_names (HasTys.same hnew.widens.same _ _ rfl
      (fun d hd => hnew d (.own (List.mem_append_left _ hd))) hty)
    (fun c hc => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
      exact Nat.le_of_eq (old.params_length.trans (by simpa [Revised.names] using hT.length.symm)))
    hfit (fun q hq => hb q (List.mem_append_left _ hq)) heq
    fun q hq => hb q (List.mem_append_right _ hq)) hst hs

end Flick.Contract
