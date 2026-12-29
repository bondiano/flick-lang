import Formal.Revision.Apart
import Formal.Revision.Reading
import Formal.Revision.Statement

/-!
# An accepted statement shows **body**

`SameBody` asks that the new body has the value of the old one wherever the old contract allows
the arguments. `sameBody_of_accepted` shows it from a certificate of the statement about both
bodies.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

variable {P Q S : Program} {stand : Val → Val}

/-! ## The statement at `Int`s -/

theorem equalBodies_agrees (hS : S.Distinct) {fuel : Nat} {ty : Ty} {old new e : Term} {b : Nat}
    {env : ValEnv} {w w' w'' : Val} (h : equalBodies S fuel ty old new b = some e)
    (hrun : Run S (.term .wraps env e) (.bool true)) (hold : Run S (.term .wraps env old) w)
    (hnew : Run S (.term .wraps env new) w')
    (hnew' : Run S (.term .wraps ((b, w) :: env) new) w'') :
    Agrees S ty w w' ∨ Agrees S ty w w'' := by
  unfold equalBodies at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    generalize hb : Val.bool true = r at hrun
    cases hrun with | cmp h₁ h₂ =>
    obtain rfl := hold.det h₁
    obtain rfl := hnew.det h₂
    simp only [Cmp.eval, Val.bool.injEq, Bool.true_eq, decide_eq_true_eq] at hb
    exact .inl (hb ▸ .int)
  · simp only [Option.some.injEq] at h
    subst h
    generalize hb : Val.bool true = r at hrun
    cases hrun with | boolEq h₁ h₂ =>
    obtain rfl := hold.det h₁
    obtain rfl := hnew.det h₂
    simp only [Val.bool.injEq, Bool.true_eq, beq_true, beq_iff_eq] at hb
    exact .inl (hb ▸ .bool)
  · obtain ⟨equal, heq, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hrun with | bind h₁ hrun =>
    obtain rfl := hold.det h₁
    cases hrun with | bind h₂ hrun =>
    obtain rfl := hnew'.det h₂
    refine .inr ((equalTerm_run hS fuel (b + 2) (x := b) (y := b + 1) heq (by omega) (by omega)
      (by rw [List.lookup_cons, show (b == b + 1) = false by simp]; simp) (by simp)).mp hrun)

/-- The types of the parameters and that of the result. -/
def Revised.types (R : Revised) : List Ty := R.fn.result :: R.fn.params.map (·.2)

theorem Reached.param {P : Program} {R : Revised} {d : Name}
    (h : Reached P (R.fn.params.map (·.2)) d) : Reached P R.types d :=
  h.mono fun _ h => by simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inr h

/-- What the compiler knows of two functions before it compares their bodies: they have the same
type, up to the names of type parameters, and both revisions declare the data types in it the same
way. The names in the statement keep apart what is not in it. -/
structure Comparable (old new : Revised) : Prop where
  result : old.fn.result.erase = new.fn.result.erase
  length : new.fn.params.length = old.fn.params.length
  decl : ∀ d, Reached old.program old.types d →
    Option.Rel Decl.Same (old.program.decl? d) (new.program.decl? d)
  names : old.names.Nodup
  distinct : old.program.Distinct
  distinct' : new.program.Distinct
  apart : ∀ d e, old.ren d = old.ren e → d = e
  apartClauses : ∀ d e, old.clauseRen d = old.clauseRen e → d = e
  apart' : ∀ d e, new.ren d = new.ren e → d = e
  shared : ∀ d, Reached old.program old.types d → old.ren d = d
  sharedClauses : ∀ d, Reached old.program (old.fn.params.map (·.2)) d → old.clauseRen d = d
  shared' : ∀ d, Reached old.program old.types d → new.ren d = d

/-- The value of a closed body at `Int`s for the stand-ins, wherever the parameters hold them. -/
theorem Revised.closed_run {R : Revised} {t : Term} {r : Name → Name}
    (hinj : ∀ d e, r d = r e → d = e) {b : Arith} {ρ : Rules}
    (hcode : ρ.code = b ∨ ρ.code = .ranged) (hunder : ∀ a, ρ.under a = b ∨ ρ.under a = .ranged)
    (hrefs : (R.close r t).refs = [])
    {env env' : ValEnv} {v : Val} (h : RunWith ρ R.program (.term b env t) v)
    (henv : EnvImage R.program (.closed r b stand) ρ.code env env') :
    ∃ w, Run S (.term b env' (R.close r t)) w ∧
      Image R.program (.closed r b stand) ρ.code v w :=
  h.carry (Change.closed_fits hinj hcode hunder) (.term ⟨.inl rfl, rfl⟩ henv
    (t.close_closes rfl (Program.closeDefs_closes rfl R.defs) hrefs))

theorem Revised.names_params {R : Revised} {t : List Val} {x : Name} {v : Val}
    (h : (R.fn.env t).lookup x = some v) : x ∈ R.names := by
  by_cases hx : x ∈ R.names
  · exact hx
  · rw [Spec.env, bindAll_other (by exact hx)] at h; simp at h

/-- The bodies of the statement at `Int`s for the stand-ins agree, if each has a value there. -/
theorem statement_agrees {old new : Revised} {fuel : Nat} {s : Fn}
    (hT : Comparable old new) (hst : statement fuel old new = some (S, s)) (hs : Meets S s)
    {toks : List Val} {m : (Val → Val) → List Val}
    (hm : MarkedAll old.program S (Reached old.program (old.fn.params.map (·.2))) toks
      (old.fn.params.map (·.2)) m)
    (hstrict : ∀ r ∈ old.fn.requires,
      HoldsWith .strict old.program (old.fn.env (m .standIn)) r)
    {v v' : Val} (hv : Yields old.program old.fn (m .standIn) v)
    (hv' : Yields new.program new.fn (m .standIn) v') {φ : Val → Int} (hφ : Choice φ) :
    ∃ w w', Image old.program (.closed old.ren .wraps fun u => .int (φ u)) .wraps v w ∧
      Image new.program (.closed new.ren .wraps fun u => .int (φ u)) .wraps v' w' ∧
      Agrees S old.fn.result.atInt w w' := by
  unfold statement at hst
  dsimp only at hst
  split at hst
  case isFalse => simp at hst
  next hrefs =>
  obtain ⟨equal, hequal, heq⟩ := Option.map_eq_some_iff.mp hst
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hS, rfl⟩ := heq
  simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff, List.all_map, List.all_eq_true,
    Function.comp_apply] at hrefs
  obtain ⟨hbody, hbody', hreqs⟩ := hrefs
  have hdistinct : S.Distinct :=
    hS ▸ merged_distinct hT.apart hT.apartClauses hT.apart' hT.distinct hT.distinct'
  rw [hS] at hequal
  let ws := m fun u => .int (φ u)
  have hcode : Rules.program.code = Arith.wraps ∨ Rules.program.code = .ranged := .inl rfl
  -- the clauses are true at these `Int`s
  have himg : ∀ {b code}, Images old.program (.closed old.ren b fun u => .int (φ u)) code
      (m .standIn) ws := hm.image (Change.closed_keeps fun d h => hT.shared d h.param)
  have himgc : ∀ {b code}, Images old.program (.closed old.clauseRen b fun u => .int (φ u)) code
      (m .standIn) ws := hm.image (Change.closed_keeps hT.sharedClauses)
  have himg' : ∀ {b code}, Images new.program (.closed new.ren b fun u => .int (φ u)) code
      (m .standIn) ws := hm.image (Change.closed_keeps fun d h => hT.shared' d h.param)
  have hreq : ∀ r ∈ old.fn.requires.map (old.close old.clauseRen),
      Holds S (bindAll old.names ws []) r := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, hw, hi⟩ := Revised.closed_run (S := S) hT.apartClauses (.inr rfl)
      (fun _ => .inr rfl) (hreqs t ht) (hstrict t ht) (.bindAll _ himgc .nil)
    rw [hi.bool_eq] at hw
    exact hw
  have hlen : ws.length = old.names.length := by
    simpa [Revised.names] using (hm.ints hφ (Ty.atInts_is _)).length.trans
      (AtInts.length (Ty.atInts_is _)).symm
  -- so the statement is true there
  have hnames : (old.fn.params.map fun p => (p.1, p.2.atInt)).map (·.1) = old.names := by
    simp [Revised.names]
  have htys : (old.fn.params.map fun p => (p.1, p.2.atInt)).map (·.2) =
      Ty.atInts (old.fn.params.map (·.2)) := by
    generalize old.fn.params = ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [Ty.atInts] using ih
  have hmeets := hs ws (by dsimp only; rw [htys]; exact hm.ints hφ (Ty.atInts_is _))
  dsimp only at hmeets
  rw [hnames] at hmeets
  obtain ⟨r, hrun, hty, hens⟩ := hmeets hreq
  obtain ⟨f, hf, happ⟩ := hens _ (.head _)
  cases hf
  cases happ with | beta happ =>
  cases happ with | var happ =>
  simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at happ
  subst happ
  -- and each body has a value there
  obtain ⟨w, hw, hi⟩ := Revised.closed_run (S := S) (env' := bindAll old.names ws [])
    hT.apart hcode (fun _ => .inl rfl) hbody hv (.bindAll _ himg .nil)
  have hb : ∀ x ∈ old.names ++ new.names, x < above (old.names ++ new.names) :=
    fun x hx => lt_above hx
  have hnew : ∀ env : ValEnv, (∀ x ∈ old.names ++ new.names,
      env.lookup x = (bindAll old.names ws []).lookup x) → ∃ w',
      Run S (.term .wraps env (applied old.names new.names (new.close new.ren new.fn.body))) w' ∧
      Image new.program (.closed new.ren .wraps fun u => .int (φ u)) .wraps v' w' := by
    intro env henv
    unfold applied
    split
    · next hsame =>
      refine Revised.closed_run (S := S) hT.apart' hcode (fun _ => .inl rfl) hbody' hv' ?_
      intro x t ht
      have hx := Revised.names_params ht
      rw [henv x (List.mem_append_right _ hx), ← hsame]
      exact EnvImage.bindAll _ himg' .nil x t ht
    · obtain ⟨w', hw', hi'⟩ := Revised.closed_run (S := S) (env' := bindAll new.names ws env)
        hT.apart' hcode (fun _ => .inl rfl) hbody' hv' (.bindAll _ himg' .nil)
      refine ⟨w', apps_run _ _ ws ?_ hlen.symm (fun p hp => ?_) (fun _ h => h) hw', hi'⟩
      · rw [hlen]; simpa [Revised.names] using hT.length
      · rw [henv p.1 (List.mem_append_left _ (List.of_mem_zip hp).1)]
        exact bindAll_lookup hT.names p hp
  obtain ⟨w', hw', hi'⟩ := hnew _ fun _ _ => rfl
  obtain ⟨w'', hw'', hi''⟩ := hnew ((above (old.names ++ new.names), w) ::
    bindAll old.names ws []) fun x hx => by
      rw [List.lookup_cons, show (x == above (old.names ++ new.names)) = false by
        simpa using Nat.ne_of_lt (hb x hx)]
  rcases equalBodies_agrees hdistinct hequal hrun hw hw' hw'' with h | h
  · exact ⟨w, w', hi, hi', h⟩
  · exact ⟨w, w'', hi, hi'', h⟩

/-- **An accepted statement shows body**, for clauses over the integers. `hs` is what the checker
shows of the statement, `hadm` what it shows of the clauses. `hold` and `hnew` say that both
bodies have a value wherever the old contract allows the arguments, stand-ins among them. -/
theorem sameBody_of_statement {old new : Revised} {fuel : Nat} {s : Fn}
    (hT : Comparable old new) (hst : statement fuel old new = some (S, s)) (hs : Meets S s)
    (hadm : Admitted old.program old.fn.toSpec) (hold : Own .exact old.program old.fn)
    (hnew : ∀ vals, Allows .exact old.program old.fn.toSpec vals →
      ∃ v, Yields new.program new.fn vals v ∧ HasTy new.program v new.fn.result) :
    SameBody .exact old.program new.program old.fn new.fn := by
  intro vals v hallows hv
  have hshares : ∀ {ts : List Ty}, (∀ d ∈ Ty.datasAll ts, d ∈ Ty.datasAll old.types) →
      Shares old.program S (Reached old.program ts) := fun {ts} hts => by
    unfold statement at hst
    dsimp only at hst
    split at hst
    · obtain ⟨_, -, heq⟩ := Option.map_eq_some_iff.mp hst
      simp only [Prod.mk.injEq] at heq
      exact heq.1 ▸ merged_shares hT.apart fun d h => hT.shared d (h.mono hts)
    · simp at hst
  have hdistinct : S.Distinct := by
    unfold statement at hst
    dsimp only at hst
    split at hst
    · obtain ⟨_, -, heq⟩ := Option.map_eq_some_iff.mp hst
      simp only [Prod.mk.injEq] at heq
      exact heq.1 ▸ merged_distinct hT.apart hT.apartClauses hT.apart' hT.distinct hT.distinct'
    · simp at hst
  obtain ⟨m, hm⟩ := HasTys.marked (hshares fun d h => by
    simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inr h) vals _
    (fun _ h => .named h) hallows.1
  have htoks := hm.typed Val.standIn
  have hstrict := hadm.standIn hallows htoks (by
    have := hm.image (R := old.program) (code := .ranged) (Change.args_keeps (stand := id))
    rwa [show (Change.args id).stand = id from rfl, hm.same] at this)
  have hallowed := allows_of_strict htoks (hm.image Change.args_keeps) hstrict
  obtain ⟨u, hu, hty, -⟩ := hold _ hallowed
  obtain ⟨u', hu', hty'⟩ := hnew _ hallowed
  have himg : ∀ {R : Program}, Images R (.body id) .wraps (m .standIn) vals := fun {R} => by
    have := hm.image (R := R) (code := .wraps) (Change.body_keeps (stand := id))
    rwa [show (Change.body id).stand = id from rfl, hm.same] at this
  obtain ⟨w, hw, hi⟩ := hu.carry Change.body_fits
    (.term ⟨rfl, rfl⟩ (.bindAll _ himg .nil) (.refl rfl rfl _))
  obtain rfl := hv.det hw
  obtain ⟨w', hw', hi'⟩ := hu'.carry Change.body_fits
    (.term ⟨rfl, rfl⟩ (.bindAll _ himg .nil) (.refl rfl rfl _))
  have hresult : ∀ d ∈ old.fn.result.datas, Reached old.program old.types d := fun d hd =>
    .named (by simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inl hd)
  have hty' : HasTy old.program u' old.fn.result :=
    HasTy.same (SameTypes.symm ⟨hT.decl, fun _ _ h hdecl _ hc _ he => .field h hdecl hc he⟩)
      u' _ hT.result.symm (fun d hd => hresult d (by
        rwa [← Ty.datas_erase, ← hT.result, Ty.datas_erase] at hd)) hty'
  obtain ⟨rfl, hsettled⟩ := Image.same (C := fun φ => .closed old.ren .wraps fun u => .int (φ u))
    (C' := fun φ => .closed new.ren .wraps fun u => .int (φ u)) (hshares fun _ h => h) hdistinct
    ⟨fun _ => rfl, fun _ => rfl, fun _ => Change.closed_keeps hT.shared,
      fun _ => Change.closed_keeps hT.shared'⟩ u hresult (Ty.atInt_is _) hty hty'
    fun φ hφ => statement_agrees hT hst hs hm hstrict hu hu' hφ
  have hne : ∀ b, ¬ (Change.body id).arith .exact b := fun _ h => nomatch h.1
  exact Image.unique hne hsettled hi hi' ▸ hw'

/-- **Accepted certificates show body.** The contract of the function is accepted in each
revision, no argument is lost, and the statement about both bodies is accepted. Then the new body
has the value of the old one wherever the old contract allows the arguments, whether a clause is
read over the integers or has a value only where each result is an `Int`. -/
theorem sameBody_of_accepted {old new : Revised} {s : Fn} {f f' : Name}
    {c c' d : Coverage} {certs certs' : List (Name × Cert)} {cert : Cert} {maxIndex fuel n : Nat}
    (hT : Comparable old new)
    (hold : (f, .ok c) ∈ session old.program maxIndex fuel [] certs)
    (hf : old.program.fn? f = some old.fn)
    (hnew : (f', .ok c') ∈ session new.program maxIndex fuel [] certs')
    (hf' : new.program.fn? f' = some new.fn)
    (hdomain : Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec)
    (hst : statement n old new = some (S, s))
    (hcert : checkFn (S.known maxIndex []) fuel s cert = .ok d)
    {a : Arith} (ha : a = .exact ∨ a = .ranged) :
    SameBody a old.program new.program old.fn new.fn := by
  have hexact : SameBody .exact old.program new.program old.fn new.fn :=
    sameBody_of_statement hT hst
      (checkFn_sound (known_of Rules.program_sound (by simp)) hcert)
      (session_admitted hold hf) (own_exact.mpr (session_meets rfl hold hf)) fun vals h =>
        let ⟨v, hv, hty, _⟩ := own_exact.mpr (session_meets rfl hnew hf') vals (hdomain vals h)
        ⟨v, hv, hty⟩
  rcases ha with rfl | rfl
  · exact hexact
  · exact fun vals v h => hexact vals v h.exact

end Flick.Contract
