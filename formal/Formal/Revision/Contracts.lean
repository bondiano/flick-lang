import Formal.Revision.Apart
import Formal.Revision.Body
import Formal.Revision.Premise

/-!
# The statements about two contracts

`domainStatement` asks that the new `require` clauses are true where the old ones are, and
`guaranteeStatement` that a result with the new `ensure` clauses has the old ones. The result is
one more parameter there, so nothing is said of either body. An accepted statement shows
**domain** (`domain_of_statement`), with each clause read over the integers. For **guarantee** see
`Formal/Revision/Guarantee.lean`.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-! ## The clauses of a contract -/

/-- The `require` clauses, each a claim about the arguments. -/
def Revised.needs (R : Revised) : List Claim :=
  R.fn.requires.map (Claim.mk R R.clauseRen R.names)

/-- An `ensure` clause applied to the parameter `r`, which stands for the result. -/
def ofResult (r : Name) (e : Term) : Term := .app e (.var r) false

/-- The `ensure` clauses, each a claim about the arguments and the result `r`. -/
def Revised.gives (R : Revised) (r : Name) : List Claim :=
  (R.fn.ensures.map (ofResult r)).map (Claim.mk R R.ren (R.names ++ [r]))

/-- A name for the result that neither revision uses. -/
def resultName (old new : Revised) : Name :=
  above (old.names ++ new.names ++ (old.fn.ensures ++ new.fn.ensures).flatMap Term.vars)

/-- The types of the parameters, and that of the result behind them. -/
def Revised.withResult (R : Revised) : List Ty := R.fn.params.map (·.2) ++ [R.fn.result]

/-- The statement, or `none` where a name is left open. -/
def asked (S : Program) (xs : List Name) (ts : List Ty) (assumed shown : List Claim) :
    Option (Program × Fn) :=
  if (assumed ++ shown).all fun c => (c.side.close c.ren c.term).refs.isEmpty then
    some (S, question xs ts assumed shown)
  else none

/-- **domain** as a contract over the closed clauses. -/
def domainStatement (old new : Revised) : Option (Program × Fn) :=
  asked (merged old.program new.program old.clauseRen old.clauseRen new.clauseRen) old.names
    (Ty.atInts (old.fn.params.map (·.2))) old.needs new.needs

/-- **guarantee** as a contract over the closed clauses. -/
def guaranteeStatement (old new : Revised) : Option (Program × Fn) :=
  let r := resultName old new
  asked (merged old.program new.program old.ren old.clauseRen new.ren) (old.names ++ [r])
    (Ty.atInts old.withResult) (old.needs ++ new.gives r) (old.gives r)

/-- The new `require` clauses, to be admitted where the old ones are true. -/
def Revised.needsUnder (new old : Revised) : Fn :=
  premised new.names (new.fn.params.map (·.2)) old.needs new.fn.requires

/-- The `ensure` clauses of a revision for any result `r`, to be admitted where `assumed` is
true. -/
def Revised.givesUnder (R : Revised) (r : Name) (assumed : List Claim) : Fn :=
  premised (R.names ++ [r]) R.withResult assumed (R.fn.ensures.map (ofResult r))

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
    (hl : R.names.length = vals.length) (hr : r ∉ e.vars) {ren : Name → Name} :
    (Claim.mk R ren (R.names ++ [r]) (ofResult r e)).Holds .program (vals ++ [v]) ↔
      HoldsOf R.program (R.fn.env vals) v e := by
  have hs : ∀ x ∈ e.vars, List.lookup x (R.fn.env vals) =
      List.lookup x ((r, v) :: bindAll R.names vals []) := fun x hx => by
    rw [List.lookup_cons, show (x == r) = false by simpa using fun h : x = r => hr (h ▸ hx)]; rfl
  simp only [Claim.Holds, HoldsWith, bindAll_append hl, ofResult]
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

theorem lt_resultName {x : Name} (h : x ∈ old.names ∨ x ∈ new.names ∨
    (∃ e ∈ old.fn.ensures, x ∈ e.vars) ∨ ∃ e ∈ new.fn.ensures, x ∈ e.vars) :
    x < resultName old new :=
  lt_above (by simpa [or_assoc] using h)

theorem HasTys.snoc {P : Program} {v : Val} {t : Ty} (hv : HasTy P v t) : {vs : List Val} →
    {ts : List Ty} → HasTys P vs ts → HasTys P (vs ++ [v]) (ts ++ [t])
  | [], [], _ => ⟨hv, trivial⟩
  | _ :: _, _ :: _, h => ⟨h.1, HasTys.snoc hv h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Ty.atInts_snoc {t : Ty} : (ts : List Ty) → Ty.atInts (ts ++ [t]) = Ty.atInts ts ++ [t.atInt]
  | [] => rfl
  | u :: ts => by simp [Ty.atInts, Ty.atInts_snoc ts]

/-! ## The statements -/

theorem asked_eq {S' : Program} {xs : List Name} {ts : List Ty} {assumed shown : List Claim}
    {s : Fn} (h : asked S' xs ts assumed shown = some (S, s)) :
    S = S' ∧ s = question xs ts assumed shown ∧
      ∀ c ∈ assumed ++ shown, (c.side.close c.ren c.term).refs = [] := by
  unfold asked at h
  split at h
  · next hrefs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm, fun c hc =>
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
  obtain ⟨rfl, rfl, hrefs⟩ := asked_eq hst
  obtain ⟨m, hm⟩ := HasTys.marked (merged_shares (Q := new.program) (r' := new.clauseRen)
    (c := old.clauseRen) hT.apartClauses hT.sharedClauses) vals _ (fun _ h => .named h) hallows.1
  have hparams : ∀ d ∈ Ty.datasAll (old.fn.params.map (·.2)), Reached old.program old.types d :=
    fun d h => (Reached.named h).param
  have hln : old.names.length = (old.fn.params.map (·.2)).length := by simp [Revised.names]
  have hlen : new.names.length = old.names.length := by simpa [Revised.names] using hT.length
  have hty := hm.typed Val.standIn
  have hvals : ∀ f, (m f).length = old.names.length := fun f =>
    (hm.typed f).length.trans hln.symm
  have hty' := HasTys.same hT.sameTypes _ _ hT.params hparams hty
  have hfit : ∀ c ∈ old.needs ++ new.needs, c.Fits m := by
    intro c hc
    have hr := hrefs c hc
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    · exact .of_keeps hT.apartClauses hT.sharedClauses hr fun hC => (hm.image hC).take _
    · exact .of_keeps hT.apartClauses' hT.sharedClauses' hr fun hC => (hm.image hC).take _
  have hnames : ∀ c ∈ old.needs ++ new.needs, c.names.length ≤ old.names.length := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    · exact Nat.le_refl _
    · exact Nat.le_of_eq hlen
  have hdecided := forall_split (l := old.needs) (l' := new.needs)
    (p := fun (before : List Claim) (c : Claim) =>
      (∀ q ∈ before, q.Holds .strict (m .standIn)) → c.Decided (m .standIn))
    (fun before c after heq => hadm.decided_alone (by
      rw [List.take_of_length_le (Nat.le_of_eq (hvals _))]; exact hty) heq)
    (hdecided m hty' fun c hc => hfit c (List.mem_append_left _ hc))
  have hshown := claims_follow hs hT.names
    (by rw [hln, (Ty.atInts_is _).length]) hnames (hm.ints (Choice.const (n := 0) (by decide))
      (Ty.atInts_is _)) hfit
    hdecided
    (by
      rw [hm.same]
      intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact hallows.2 t ht)
  refine ⟨HasTys.same hT.sameTypes _ _ hT.params hparams hallows.1, fun t ht => ?_⟩
  have := hshown _ (List.mem_map_of_mem ht)
  rwa [hm.same] at this

/-- **An accepted statement shows domain**, for clauses over the integers. `hadm` and `hadm'` are
what the checker shows of the clauses of each contract alone. -/
theorem domain_of_statement {s : Fn} (hT : Comparable old new)
    (hadm : Admitted old.program old.fn.toSpec) (hadm' : Admitted new.program new.fn.toSpec)
    (hst : domainStatement old new = some (S, s)) (hs : Meets S s) :
    Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec :=
  domain_of_decided hT hadm (fun m hty _ before c after heq hb => hadm'.decided_alone (by
      rw [List.take_of_length_le (by rw [hty.length]; simp [Revised.names])]; exact hty) heq
    fun q hq => hb q (List.mem_append_right _ hq)) hst hs

/-- **It does so too** where the new clauses are admitted only under the old ones, as those of a
contract may be that its function does not keep. -/
theorem domain_of_premised {s : Fn} {data : List (Name × Decl)} {T : Name → Prop}
    (hT : Comparable old new) (hnew : ∀ d ∈ Ty.datasAll (new.fn.params.map (·.2)), T d)
    (hdata : Widens new.program data T) (hadm : Admitted old.program old.fn.toSpec)
    (hadm' : Admitted (new.program.withData data) (new.needsUnder old).toSpec)
    (hst : domainStatement old new = some (S, s)) (hs : Meets S s) :
    Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec :=
  domain_of_decided hT hadm (fun m hty hfit before c after heq hb => hadm'.decided hT.names'
    (by simp [Revised.names]) (HasTys.same hdata.same _ _ rfl hnew hty)
    (fun c hc => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
      exact Nat.le_of_eq (by simpa [Revised.names] using hT.length.symm)) hfit
    (fun q hq => hb q (List.mem_append_left _ hq)) heq
    fun q hq => hb q (List.mem_append_right _ hq)) hst hs

end Flick.Contract
