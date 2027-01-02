import Formal.Revision.Apart
import Formal.Revision.Claim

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

/-- What the parameters are called in a statement that is over them. In Rust a parameter without a
name, as `_`, is `$unusedN` in the terms and `_N` in the statement. No source can write either, so
no clause and no body looks it up. -/
structure Revised.Asked (R : Revised) : Prop where
  length : R.asked.length = R.names.length
  nodup : R.asked.Nodup
  kept : ∀ t ∈ R.fn.body :: R.fn.requires, ∀ p ∈ R.names.zip R.asked, p.1 = p.2 ∨ p.1 ∉ t.vars

theorem Revised.Asked.of_names {R : Revised} (h : R.asked = R.names) (hn : R.names.Nodup) :
    R.Asked where
  length := by rw [h]
  nodup := h ▸ hn
  kept _ _ p hp := .inl (by
    rw [h, List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl)

theorem zip_asked {used : List Name} {x : Name} {w : Val} : {xs ys : List Name} → {ws : List Val} →
    ys.length = xs.length → (∀ p ∈ xs.zip ys, p.1 = p.2 ∨ p.1 ∉ used) → x ∈ used →
    (x, w) ∈ xs.zip ws → (x, w) ∈ ys.zip ws
  | [], _, _, _, _, _, h | _ :: _, _, [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | y :: xs, z :: ys, u :: ws, hl, hs, hx, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h hs ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨(hs _ (.inl rfl)).resolve_right (fun h => h hx), rfl⟩
    · exact .inr (zip_asked (by simpa using hl) (fun p hp => hs p (.inr hp)) hx h)

/-- So a term of the function finds the same there. -/
theorem Revised.Asked.env {R : Revised} (h : R.Asked) {t : Term}
    (ht : t ∈ R.fn.body :: R.fn.requires) {C : Change} {code : Arith} {vs ws : List Val}
    (hi : Images P C code vs ws) :
    EnvImage P C code t.vars (R.fn.env vs) (bindAll R.asked ws []) := fun _ hx _ hv =>
  have ⟨w, hw, hi⟩ := Images.zip _ hi (lookup_bindAll hv)
  ⟨w, bindAll_lookup h.nodup _ (zip_asked h.length (h.kept t ht) hx hw), hi⟩

/-- What the compiler knows of two functions before it compares their bodies: they have the same
type, up to the names of type parameters, and both revisions declare the data types in it the same
way. The names in the statement keep apart what is not in it. -/
structure Comparable (old new : Revised) : Prop where
  result : old.fn.result.erase = new.fn.result.erase
  params : Ty.erases (old.fn.params.map (·.2)) = Ty.erases (new.fn.params.map (·.2))
  decl : ∀ d, Reached old.program old.types d →
    Option.Rel Decl.Same (old.program.decl? d) (new.program.decl? d)
  names : old.names.Nodup
  names' : new.names.Nodup
  asked : old.Asked
  asked' : new.Asked
  distinct : old.program.Distinct
  distinct' : new.program.Distinct
  apart : ∀ d e, old.ren d = old.ren e → d = e
  apartClauses : ∀ d e, old.clauseRen d = old.clauseRen e → d = e
  apart' : ∀ d e, new.ren d = new.ren e → d = e
  apartClauses' : ∀ d e, new.clauseRen d = new.clauseRen e → d = e
  shared : ∀ d, Reached old.program old.types d → old.ren d = d
  sharedClauses : ∀ d, Reached old.program (old.fn.params.map (·.2)) d → old.clauseRen d = d
  shared' : ∀ d, Reached old.program old.types d → new.ren d = d
  sharedClauses' : ∀ d, Reached old.program (old.fn.params.map (·.2)) d → new.clauseRen d = d

theorem Comparable.length {old new : Revised} (hT : Comparable old new) :
    new.fn.params.length = old.fn.params.length := by
  have := congrArg List.length hT.params
  simpa only [Ty.erases_length, List.length_map] using this.symm

/-- The data types in the type of the functions are the same in both programs. -/
theorem Comparable.sameTypes {old new : Revised} (hT : Comparable old new) :
    SameTypes old.program new.program (Reached old.program old.types) :=
  ⟨hT.decl, fun _ _ h hdecl _ hc _ he => .field h hdecl hc he⟩

/-- Those in the types of the parameters too. -/
theorem Comparable.sameParams {old new : Revised} (hT : Comparable old new) :
    SameTypes old.program new.program (Reached old.program (old.fn.params.map (·.2))) :=
  ⟨fun d h => hT.decl d h.param, fun _ _ h hdecl _ hc _ he => .field h hdecl hc he⟩

theorem Revised.names_params {R : Revised} {t : List Val} {x : Name} {v : Val}
    (h : (R.fn.env t).lookup x = some v) : x ∈ R.names := by
  by_cases hx : x ∈ R.names
  · exact hx
  · rw [Spec.env, bindAll_other (by exact hx)] at h; simp at h

/-- What a statement about two bodies is. -/
theorem statement_eq {old new : Revised} {fuel : Nat} {s : Fn}
    (h : statement fuel old new = some (S, s)) : S = declaring (bodyParts old new) ∧
      (∀ t ∈ old.close old.ren old.fn.body :: new.close new.ren new.fn.body ::
        old.fn.requires.map (old.close old.clauseRen), t.refs = []) ∧
      ∃ equal, equalBodies S fuel old.fn.result.atInt (old.close old.ren old.fn.body)
        (applied (old.asked.zip (Ty.atInts (old.fn.params.map (·.2)))) new.params
          (new.close new.ren new.fn.body)) (above (old.asked ++ new.names)) = some equal ∧
        s = { params := old.asked.zip (Ty.atInts (old.fn.params.map (·.2))), result := .bool
              requires := old.fn.requires.map (old.close old.clauseRen)
              ensures := [.lam 0 (.var 0)], body := equal } := by
  unfold statement at h
  dsimp only at h
  split at h
  · next hrefs =>
    obtain ⟨equal, hequal, heq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨rfl, fun t ht => List.isEmpty_iff.mp (List.all_eq_true.mp hrefs t ht), equal, hequal,
      rfl⟩
  · simp at h

theorem Comparable.bodyDistinct {old new : Revised} (hT : Comparable old new) :
    (declaring (bodyParts old new)).Distinct :=
  declaring_distinct fun p hp => by
    simp only [bodyParts, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | ⟨_, -, rfl⟩ | rfl
    · exact ⟨hT.apart', hT.distinct'⟩
    · exact ⟨hT.apartClauses, hT.distinct⟩
    · exact ⟨hT.apart, hT.distinct⟩

/-- The bodies of the statement at `Int`s for the stand-ins agree, if each has a value there. -/
theorem statement_agrees {old new : Revised} {fuel : Nat} {s : Fn}
    (hT : Comparable old new) (hst : statement fuel old new = some (S, s)) (hs : Meets S s)
    {toks : List Val} {m : (Val → Val) → List Val}
    (hm : MarkedAll new.program S (Reached old.program (old.fn.params.map (·.2))) toks
      (old.fn.params.map (·.2)) m)
    (hstrict : ∀ r ∈ old.fn.requires,
      HoldsWith .strict old.program (old.fn.env (m .standIn)) r)
    {v v' : Val} (hv : Yields old.program old.fn (m .standIn) v)
    (hv' : Yields new.program new.fn (m .standIn) v') {φ : Val → Int} (hφ : Choice φ) :
    ∃ w w', Image old.program (.closed old.ren .wraps fun u => .int (φ u)) .wraps v w ∧
      Image new.program (.closed new.ren .wraps fun u => .int (φ u)) .wraps v' w' ∧
      Agrees S old.fn.result.atInt w w' := by
  obtain ⟨hS, hrefs, equal, hequal, rfl⟩ := statement_eq hst
  simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hrefs
  obtain ⟨hbody, hbody', hreqs⟩ := hrefs
  have hdistinct : S.Distinct := hS ▸ hT.bodyDistinct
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
      Holds S (bindAll old.asked ws []) r := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, hw, hi⟩ := Revised.closed_run (S := S) hT.apartClauses (.inr rfl)
      (fun _ => .inr rfl) (hreqs t ht) (hstrict t ht) (hT.asked.env (.tail _ ht) himgc)
    rw [hi.bool_eq] at hw
    exact hw
  have hlen : ws.length = old.names.length := by
    simpa [Revised.names] using (hm.ints hφ (Ty.atInts_is _)).length.trans
      (AtInts.length (Ty.atInts_is _)).symm
  -- so the statement is true there
  have hl : old.asked.length = (Ty.atInts (old.fn.params.map (·.2))).length := by
    simp [hT.asked.length, Ty.atInts_length, Revised.names]
  have hnames : (old.asked.zip (Ty.atInts (old.fn.params.map (·.2)))).map (·.1) = old.asked :=
    List.map_fst_zip (Nat.le_of_eq hl)
  have hmeets := hs ws (by
    dsimp only
    rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]
    exact hm.ints hφ (Ty.atInts_is _))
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
  obtain ⟨w, hw, hi⟩ := Revised.closed_run (S := S) (env' := bindAll old.asked ws [])
    hT.apart hcode (fun _ => .inl rfl) hbody hv (hT.asked.env (.head _) himg)
  have hnew : ∀ env : ValEnv, (∀ x ∈ old.asked ++ new.names,
      env.lookup x = (bindAll old.asked ws []).lookup x) → ∃ w',
      Run S (.term .wraps env (applied (old.asked.zip (Ty.atInts (old.fn.params.map (·.2))))
        new.params (new.close new.ren new.fn.body))) w' ∧
      Image new.program (.closed new.ren .wraps fun u => .int (φ u)) .wraps v' w' := by
    intro env henv
    unfold applied
    rw [hnames, new.params_names]
    split
    · next hsame =>
      have hsame : new.names = old.asked := by
        rw [← new.params_names, sameParams_names hsame, hnames]
      refine Revised.closed_run (S := S) hT.apart' hcode (fun _ => .inl rfl) hbody' hv' ?_
      intro x hx' t ht
      have hx := Revised.names_params ht
      rw [henv x (List.mem_append_right _ hx), ← hsame]
      exact EnvImage.bindAll _ himg' .nil x hx' t ht
    · obtain ⟨w', hw', hi'⟩ := Revised.closed_run (S := S) (env' := bindAll new.names ws env)
        hT.apart' hcode (fun _ => .inl rfl) hbody' hv' (.bindAll _ himg' .nil)
      refine ⟨w', apps_run _ _ ws ?_ (hT.asked.length.trans hlen.symm) (fun p hp => ?_)
        (fun _ h => h) hw', hi'⟩
      · rw [hlen]; simpa [Revised.names] using hT.length
      · rw [henv p.1 (List.mem_append_left _ (List.of_mem_zip hp).1)]
        exact bindAll_lookup hT.asked.nodup p hp
  obtain ⟨w', hw', hi'⟩ := hnew _ fun _ _ => rfl
  obtain ⟨w'', hw'', hi''⟩ := hnew ((above (old.asked ++ new.names), w) ::
    bindAll old.asked ws []) fun x hx => by
      rw [List.lookup_cons, show (x == above (old.asked ++ new.names)) = false by
        simpa using Nat.ne_of_lt (lt_above hx)]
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
  obtain ⟨hS, -⟩ := statement_eq hst
  have hdistinct : S.Distinct := hS ▸ hT.bodyDistinct
  have hparams : ∀ d ∈ Ty.datasAll (old.fn.params.map (·.2)),
      Reached old.program (old.fn.params.map (·.2)) d := fun _ h => .named h
  -- the statement has the data types of the new revision, so the values are looked at there
  obtain ⟨m, hm⟩ := HasTys.marked (S := S) (hS ▸ declaring_shares hT.apart'
    (fun d h => hT.shared' d h.param) hT.sameParams.symm.fields) vals _ hparams
    (HasTys.same hT.sameParams _ _ rfl hparams hallows.1)
  have htoks := HasTys.same hT.sameParams.symm _ _ rfl hparams (hm.typed Val.standIn)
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
    HasTy.same hT.sameTypes.symm
      u' _ hT.result.symm (fun d hd => hresult d (by
        rwa [← Ty.datas_erase, ← hT.result, Ty.datas_erase] at hd)) hty'
  have hty := HasTy.same hT.sameTypes u _ rfl hresult hty
  have hty' := HasTy.same hT.sameTypes u' _ rfl hresult hty'
  obtain ⟨rfl, hsettled⟩ := Image.same (R := new.program) (S := S)
    (C := fun φ => .closed old.ren .wraps fun u => .int (φ u))
    (C' := fun φ => .closed new.ren .wraps fun u => .int (φ u))
    (hS ▸ declaring_shares hT.apart' hT.shared' hT.sameTypes.symm.fields) hdistinct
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
