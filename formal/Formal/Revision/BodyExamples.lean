import Formal.Revision.Body
import Formal.Revision.Examples

/-!
# What the statement about two bodies accepts

`swapped`: from the certificates alone to the same value, at arguments of any type. `kept_apart`
and `unnamed_old` are about what differs in the term that is checked: the order of constructors,
and a parameter without a name. The rest are pairs that no certificate can prove, each with one
thing changed: the sides are swapped, the assumption is dropped, a branch is changed. `detour` is
refused though both bodies return the same value, for the statement also asks that each result on
the way is an `Int`.

`helper_wraps` is a pair that differs and whose statement is accepted. The clause names a helper
that adds, and the helper wraps in the program and does not once it is in place. So the statement
says nothing unless the clauses are admitted (`Admitted`), which the checker has to find out of
the clauses as they are written.
-/

namespace Flick.Contract.Examples

open Flick.FixedWidth Flick.Omega Flick.Refine

/-- A function of a program without data types. -/
def side (g : Fn) (defs : List (Def × Term) := []) : Revised where
  program := { defs, fns := [(1, g)] }
  fn := g
  defs := defs.map (·.1)
  ren := id
  clauseRen := id

theorem comparable {old new : Revised} (hr : old.fn.result.erase = new.fn.result.erase)
    (hp : Ty.erases (old.fn.params.map (·.2)) = Ty.erases (new.fn.params.map (·.2)))
    (hn : old.names.Nodup) (hn' : new.names.Nodup)
    (ha : old.Asked := by exact .of_names rfl (by decide))
    (ha' : new.Asked := by exact .of_names rfl (by decide))
    (hd : old.program.data = [] ∧ new.program.data = [] := by exact ⟨rfl, rfl⟩)
    (hs : old.ren = id ∧ old.clauseRen = id ∧ new.ren = id ∧ new.clauseRen = id := by
      exact ⟨rfl, rfl, rfl, rfl⟩) : Comparable old new where
  result := hr
  params := hp
  decl d _ := by simp only [Program.decl?, hd, List.lookup_nil]; exact .none
  names := hn
  names' := hn'
  asked := ha
  asked' := ha'
  distinct _ _ h := by simp [hd, Program.decl?] at h
  distinct' _ _ h := by simp [hd, Program.decl?] at h
  apart _ _ h := by simpa [hs] using h
  apartClauses _ _ h := by simpa [hs] using h
  apart' _ _ h := by simpa [hs] using h
  apartClauses' _ _ h := by simpa [hs] using h
  shared _ _ := by simp [hs]
  sharedClauses _ _ := by simp [hs]
  shared' _ _ := by simp [hs]
  sharedClauses' _ _ := by simp [hs]

/-! ## Accepted -/

def pair (s t : Term) : Term := .app (.app (.con (.tuple 2)) s false) t false

/-- `fn (x, y) -> (y, x)`, for `x` and `y` of any types. -/
def swap : Fn where
  params := [(0, .rigid 7), (1, .rigid 8)]
  result := .tuple [.rigid 8, .rigid 7]
  requires := []
  ensures := []
  body := pair (.var 1) (.var 0)

/-- `fn (a, b) -> turn (a, b)`, with other names. -/
def swap' : Fn where
  params := [(3, .rigid 5), (4, .rigid 6)]
  result := .tuple [.rigid 6, .rigid 5]
  requires := []
  ensures := []
  body := .app (.ref (.value 2)) (pair (.var 3) (.var 4)) false

/-- `turn = fn p -> match p with (l, r) -> (r, l)` -/
def turn : List (Def × Term) :=
  [(.value 2, .lam 0 (.case (.var 0) [(.con (.tuple 2) [.bind 1, .bind 2],
    pair (.var 2) (.var 1))]))]

/-- Whether the checker accepts the certificate of the statement. -/
def accepts (statement : Option (Program × Fn)) (cert : Cert) : Bool :=
  match statement with
  | some p => (checkFn (p.1.known 9 []) 40 p.2 cert).isOk
  | none => false

/-- The same of the statement about two bodies. -/
def proves (old new : Revised) (cert : Cert) : Bool := accepts (statement 9 old new) cert

/-- Whether it accepts the contract of the function. -/
def keeps (R : Revised) (cert : Cert) : Bool :=
  (checkFn (R.program.known 9 []) 40 R.fn cert).isOk

theorem ok_of_isOk {ε α : Type} : {x : Except ε α} → x.isOk = true → ∃ a, x = .ok a
  | .ok a, _ => ⟨a, rfl⟩

theorem session_of_keeps {R : Revised} {cert : Cert} (hf : R.program.fn? 1 = some R.fn)
    (h : keeps R cert = true) : ∃ c, (1, .ok c) ∈ session R.program 9 40 [] [(1, cert)] := by
  obtain ⟨c, hc⟩ := ok_of_isOk h
  exact ⟨c, by simp [session, hf, hc]⟩

/-- **Accepted certificates, and so the same value**, whatever the arguments are. -/
theorem of_proves {old new : Revised} {c₁ c₂ c₃ : Cert}
    (hT : Comparable old new) (hf : old.program.fn? 1 = some old.fn)
    (hf' : new.program.fn? 1 = some new.fn) (h₁ : keeps old c₁ = true) (h₂ : keeps new c₂ = true)
    (hd : Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec)
    (h₃ : proves old new c₃ = true) (ha : a = .exact ∨ a = .ranged) :
    SameBody a old.program new.program old.fn new.fn := by
  obtain ⟨_, h₁⟩ := session_of_keeps hf h₁
  obtain ⟨_, h₂⟩ := session_of_keeps hf' h₂
  unfold proves accepts at h₃
  split at h₃
  · next p hp =>
    obtain ⟨_, h₃⟩ := ok_of_isOk h₃
    exact sameBody_of_accepted hT h₁ hf h₂ hf' hd hp h₃ ha
  · simp at h₃

/-- The new contract has no clause, so it allows what the old one did. -/
theorem domain_free {g g' : Fn} {defs defs' : List (Def × Term)}
    (hp : Ty.datasAll (g.params.map (·.2)) = [])
    (hs : Ty.erases (g.params.map (·.2)) = Ty.erases (g'.params.map (·.2)))
    (h : g'.requires = []) :
    Domain .exact (side g defs).program (side g' defs').program g.toSpec g'.toSpec :=
  fun vals hv => (allows_free h).mpr (HasTys.same (T := fun _ => False)
    ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩ vals _ hs (by simp [hp]) hv.1)

theorem swapped (ha : a = .exact ∨ a = .ranged) :
    SameBody a (side swap).program (side swap' turn).program swap swap' :=
  of_proves (c₁ := .leaf .trivial) (c₂ := .leaf .trivial) (c₃ := .leaf .trivial)
    (comparable rfl rfl (by decide) (by decide)) rfl rfl (by decide +kernel) (by decide +kernel)
    (domain_free rfl rfl rfl) (by decide +kernel) ha

/-- `None` and `Some` of `Option a` -/
def options : List (Name × List Ty) := [(1, []), (2, [.rigid 0])]

/-- `Option a`, and a type 8 that each revision declares in its own way: `Box Int Int` was a type
of the old one, `Box (Option Int)` is one of the new. -/
def types (option : List (Name × List Ty)) (box : List Ty) : List (Name × Decl) :=
  [(7, { params := [0], ctors := option }), (8, { params := [], ctors := [(1, box)] })]

/-- `fn x -> x`, for an `Option a` -/
def same : Fn where
  params := [(0, .data 7 [.rigid 3])]
  result := .data 7 [.rigid 3]
  requires := []
  ensures := []
  body := .var 0
/-- `fn x -> match Box x with Box y -> match y with None -> None | Some z -> Some z` -/
def boxed : Fn := { same with
  body := .case (.app (.con (.data 8 1 1)) (.var 0) false) [(.con (.data 8 1 1) [.bind 5],
    .case (.var 5) [(.con (.data 7 1 0) [], .con (.data 7 1 0)),
      (.con (.data 7 2 1) [.bind 6], .app (.con (.data 7 2 1)) (.var 6) false)])] }

/-- `8` and `n` change places. -/
def swapName (n d : Name) : Name := if d = 8 then n else if d = n then 8 else d

theorem swapName_inj {n : Name} (d e : Name) (h : swapName n d = swapName n e) : d = e := by
  unfold swapName at h
  grind

def typed (g : Fn) (option : List (Name × List Ty)) (box : List Ty) (n : Name) : Revised where
  program := { data := types option box, fns := [(1, g)] }
  fn := g
  defs := []
  ren := swapName n
  clauseRen := swapName n

theorem reached_option {g : Fn} {box : List Ty} {n d : Name}
    (hg : Ty.datasAll (typed g options box n).types = [7, 7])
    (h : Reached (typed g options box n).program (typed g options box n).types d) : d = 7 := by
  induction h with
  | named h => rw [hg] at h; simpa using h
  | field _ hdecl hc he ih =>
    subst ih
    obtain rfl := Option.some.inj hdecl
    simp only [options, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Ty.datasAll, Ty.datas] at he

theorem types_distinct {g : Fn} {option : List (Name × List Ty)} {box : List Ty} {n : Name}
    (ho : option = options ∨ option = options.reverse) :
    (typed g option box n).program.Distinct := by
  intro d decl h k ts us hts hus
  simp only [Program.decl?, typed, types, List.lookup_cons] at h
  split at h
  · obtain rfl := Option.some.inj h
    rcases ho with rfl | rfl <;>
      simp only [options, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hts hus <;>
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · split at h
    · obtain rfl := Option.some.inj h
      simp_all
    · simp at h

theorem options_same : Decl.Same { params := [0], ctors := options }
    { params := [0], ctors := options.reverse } :=
  ⟨rfl, by simp [Decl.place, options, or_comm]⟩

/-- Two functions of the type `Option a -> Option a`. The new revision declares `Some` first. -/
theorem options_comparable {rs es rs' es' : List Term} {t t' : Term} {box box' : List Ty} :
    Comparable (typed { same with requires := rs, ensures := es, body := t } options box 208)
      (typed { same with requires := rs', ensures := es', body := t' } options.reverse box' 108)
    where
  result := rfl
  params := rfl
  decl d h := by rw [reached_option rfl h]; exact .some options_same
  names := show [0].Nodup by decide
  names' := show [0].Nodup by decide
  asked := .of_names rfl (show [0].Nodup by decide)
  asked' := .of_names rfl (show [0].Nodup by decide)
  distinct := types_distinct (.inl rfl)
  distinct' := types_distinct (.inr rfl)
  apart := swapName_inj
  apartClauses := swapName_inj
  apart' := swapName_inj
  apartClauses' := swapName_inj
  shared d h := by rw [reached_option rfl h]; rfl
  sharedClauses d h := by rw [reached_option rfl h.param]; rfl
  shared' d h := by rw [reached_option rfl h]; rfl
  sharedClauses' d h := by rw [reached_option rfl h.param]; rfl

/-- **A type of one revision alone is no other one of the same name**, and an `Option` of any
values comes out as it went in, though the new revision declares `Some` first. -/
theorem kept_apart (ha : a = .exact ∨ a = .ranged) :
    SameBody a (typed same options [.int, .int] 208).program
      (typed boxed options.reverse [.data 7 [.int]] 108).program same boxed :=
  of_proves (c₁ := .leaf .trivial) (c₂ := .cases [(2, .leaf .trivial), (1, .leaf .trivial)])
    (c₃ := .cases [(2, .leaf .trivial), (1, .leaf .trivial)]) options_comparable
    rfl rfl (by decide +kernel) (by decide +kernel)
    (fun vals h => (allows_free rfl).mpr (HasTys.same options_comparable.sameTypes vals _ rfl
      (fun d hd => by obtain rfl := List.mem_singleton.mp hd; exact .named (by decide)) h.1))
    (by decide +kernel) ha

/-- The statement declares `Option` as the new revision does. So a certificate has the cases in
that order and not in the old one. -/
theorem order_of_new : proves (typed same options [.int, .int] 208)
    (typed boxed options.reverse [.data 7 [.int]] 108)
    (.cases [(1, .leaf .trivial), (2, .leaf .trivial)]) = false := by decide +kernel

/-- `fn n y -> if n <= 0 then (y, y) else (y, y)` -/
def twice : Fn where
  params := [(0, .int), (1, .rigid 3)]
  result := .tuple [.rigid 3, .rigid 3]
  requires := []
  ensures := []
  body := .ite (.cmp .le (.var 0) (.int 0)) (pair (.var 1) (.var 1)) (pair (.var 1) (.var 1))

/-- `fn _ y -> (y, y)`. In Rust `_` is `$unused0` in the terms, 90 here. -/
def twice' : Fn :=
  { twice with params := [(90, .int), (1, .rigid 3)], body := pair (.var 1) (.var 1) }

/-- And it is `_0` in a statement over the parameters of this function, 70 here. -/
def unnamed : Revised := { side twice' with asked := [70, 1] }

theorem unnamed_asked : unnamed.Asked := ⟨rfl, by decide, by decide⟩

/-- **A parameter without a name in one revision**, the old one, -/
theorem unnamed_old (ha : a = .exact ∨ a = .ranged) :
    SameBody a unnamed.program (side twice).program twice' twice :=
  of_proves (old := unnamed) (new := side twice) (c₁ := .leaf .trivial)
    (c₂ := .branch (.leaf .trivial) (.leaf .trivial))
    (c₃ := .branch (.leaf .trivial) (.leaf .trivial))
    (comparable rfl rfl (by decide) (by decide) (ha := unnamed_asked)) rfl rfl
    (by decide +kernel) (by decide +kernel) (domain_free (g := twice') rfl rfl rfl)
    (by decide +kernel) ha

/-- **or the new one.** -/
theorem unnamed_new (ha : a = .exact ∨ a = .ranged) :
    SameBody a (side twice).program unnamed.program twice twice' :=
  of_proves (old := side twice) (new := unnamed) (c₁ := .branch (.leaf .trivial) (.leaf .trivial))
    (c₂ := .leaf .trivial) (c₃ := .branch (.leaf .trivial) (.leaf .trivial))
    (comparable rfl rfl (by decide) (by decide) (ha' := unnamed_asked)) rfl rfl
    (by decide +kernel) (by decide +kernel) (domain_free (g' := twice') rfl rfl rfl)
    (by decide +kernel) ha

/-! ## Refused -/

/-- `if b then 1 else 2`, for `b` alone. -/
def guarded : Fn := { one with requires := [.var 0], ensures := [] }
/-- `1` -/
def first : Fn := func [.bool] [] [] (.int 1)

/-- **Under the clause of the old contract the bodies return the same**: the other branch is
dead. -/
theorem assumed (ha : a = .exact ∨ a = .ranged) :
    SameBody a (side guarded).program (side first).program guarded first :=
  of_proves (c₁ := .branch (.leaf .trivial) (.dead .trivial)) (c₂ := .leaf .trivial)
    (c₃ := .branch (.leaf .trivial) (.dead .trivial)) (comparable rfl rfl (by decide) (by decide))
    rfl rfl (by decide +kernel) (by decide +kernel) (domain_free rfl rfl rfl) (by decide +kernel) ha

/-- A statement that is false at some arguments has no certificate. -/
theorem no_proof {old new : Revised} {S : Program} {s : Fn} {ρ : Rules} {vals : List Val}
    (hst : statement 9 old new = some (S, s)) (hρ : ρ.Sound)
    (ht : HasTys S vals (s.params.map (·.2)))
    (hr : ∀ r ∈ s.requires, HoldsWith ρ S (bindAll (s.params.map (·.1)) vals []) r)
    (h : ∀ v, RunWith ρ S (.term ρ.code (bindAll (s.params.map (·.1)) vals []) s.body) v →
      v = .bool false) (cert : Cert) : proves old new cert = false := by
  refine Bool.eq_false_iff.mpr fun hp => ?_
  simp only [proves, accepts, hst] at hp
  obtain ⟨_, hok⟩ := ok_of_isOk hp
  obtain ⟨v, hv, -, he⟩ := checkFn_sound (known_of hρ (by simp)) hok vals ht hr
  obtain rfl := h v hv
  have hens : Term.lam 0 (.var 0) ∈ s.ensures := by
    unfold statement at hst
    dsimp only at hst
    split at hst
    · obtain ⟨_, -, heq⟩ := Option.map_eq_some_iff.mp hst
      simp only [Prod.mk.injEq] at heq
      exact heq.2 ▸ .head _
    · simp at hst
  obtain ⟨f, hf, hr⟩ := he _ hens
  cases hf
  cases hr with | beta hr =>
  cases hr with | var hr =>
  simp at hr

theorem max_arg {P : Program} : HasTys P [.int 2147483647] [.int] :=
  ⟨hasTy_int (by decide), trivial⟩

/-- `b` is `false`, no clause is assumed, and the statement is false there. -/
theorem no_proof_false {old new : Revised} {S : Program} {s : Fn}
    (hst : statement 9 old new = some (S, s)) (ht : s.params.map (·.2) = [.bool])
    (hr : s.requires = [])
    (h : compute S 9 (.term .wraps (bindAll (s.params.map (·.1)) [.bool false] []) s.body) =
      some (.bool false)) (cert : Cert) : proves old new cert = false :=
  no_proof hst Rules.program_sound (ht ▸ bool_arg) (by simp [hr]) (fun _ hv => hv.det (run h)) cert

/-- **No certificate without the clause**: at `false` the results are `2` and `1`. -/
theorem dropped (cert : Cert) :
    proves (side { guarded with requires := [] }) (side first) cert = false :=
  no_proof_false rfl rfl rfl rfl cert

/-- **Nor with the sides swapped**: the clause is the new contract's then, and says nothing. -/
theorem other_way (cert : Cert) : proves (side first) (side guarded) cert = false :=
  no_proof_false rfl rfl rfl rfl cert

/-- **Nor with one branch changed.** -/
theorem branch_changed (cert : Cert) : proves (side one)
    (side { one with body := .ite (.var 0) (.int 1) (.int 3) }) cert = false :=
  no_proof_false rfl rfl rfl rfl cert

/-- **Nor for `x + 1 - 1` against `x`**, though both return the same (`hidden_range`): at the
largest `Int` the sum is none. -/
theorem detour_refused (cert : Cert) : proves (side detour) (side plain) cert = false :=
  no_proof (vals := [.int 2147483647]) rfl Rules.strict_sound
    max_arg (fun _ h => absurd h List.not_mem_nil) (fun v h => by
      cases h with | cmp h _ =>
      cases h with | sub h _ _ =>
      cases h with | add hx h₁ hr =>
      cases hx with | var hx =>
      cases h₁
      cases hx
      simp [Arith.result] at hr) cert

/-! ## A clause that says another thing once its names are gone -/

/-- `total = fn a b -> a + b + b` -/
def total : List (Def × Term) :=
  [(.value 2, .lam 0 (.lam 1 (.add (.add (.var 0) (.var 1)) (.var 1))))]
/-- `total x 1 <= 10` -/
def within : Term :=
  .cmp .le (.app (.app (.ref (.value 2)) (.var 0) false) (.int 1) false) (.int 10)
/-- `x` -/
def kept : Fn := func [.int] [within] [] (.var 0)
/-- `if 9 <= x then 0 else x` -/
def reset : Fn := func [.int] [within] [] (.ite (.cmp .le (.int 9) (.var 0)) (.int 0) (.var 0))

/-- At the largest `Int` the helper wraps, so the program allows it. -/
theorem kept_allows : Allows .exact (side kept total).program kept.toSpec [.int 2147483647] :=
  ⟨max_arg, fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact run rfl⟩

theorem reset_yields {P Q : Program} {vals : List Val} (h : HasTys P vals [.int]) :
    ∃ v, Yields Q reset vals v ∧ HasTy Q v .int := by
  obtain ⟨n, rfl, hn⟩ := int_arg h
  by_cases h9 : 9 ≤ n
  · exact ⟨.int 0, .ite (.cmp .int (.var rfl)) (by simpa [Cmp.eval, h9] using .int),
      hasTy_int (by decide)⟩
  · exact ⟨.int n, .ite (.cmp .int (.var rfl)) (by simpa [Cmp.eval, h9] using .var rfl), hn⟩

/-- **Two bodies that differ, and an accepted statement**: over the integers the clause is
`x + 1 + 1 <= 10`, and says that `9 <= x` is false. Both functions keep their contracts, which are
the same. -/
theorem helper_wraps :
    proves (side kept total) (side reset total)
      (.branch (.dead (.omega (.derive [.comb [(2, 1), (3, 1)]] (.absurd 4)))) (.leaf .trivial)) =
        true ∧
    Own .exact (side kept total).program kept ∧ Own .exact (side reset total).program reset ∧
    ¬ SameBody .exact (side kept total).program (side reset total).program kept reset := by
  refine ⟨by decide +kernel, fun vals h => ?_, fun vals h => ?_, fun h =>
    not_run (v := .int 0) rfl (by simp) (h _ (.int 2147483647) kept_allows (run rfl))⟩
  · obtain ⟨n, rfl, hn⟩ := int_arg h.1
    exact ⟨.int n, .var rfl, hn, promises_free rfl⟩
  · obtain ⟨v, hv, hty⟩ := reset_yields h.1
    exact ⟨v, hv, hty, promises_free rfl⟩

/-- So the clause is not admitted, -/
theorem not_admitted : ¬ Admitted (side kept total).program kept.toSpec := fun h => by
  obtain ⟨hp, hold, -, hne⟩ := helper_wraps
  unfold proves accepts at hp
  split at hp
  · next p hst =>
    obtain ⟨_, hok⟩ := ok_of_isOk hp
    exact hne (sameBody_of_statement (comparable rfl rfl (by decide) (by decide)) hst
      (checkFn_sound (known_of Rules.program_sound (by simp)) hok) h hold fun _ hv =>
        reset_yields hv.1)
  · simp at hp

/-- **and the checker does not accept the contract, by any certificate.** -/
theorem helper_refused (cert : Cert) : keeps (side kept total) cert = false :=
  Bool.eq_false_iff.mpr fun h =>
    have ⟨_, h⟩ := session_of_keeps rfl h
    not_admitted (session_admitted h rfl)

end Flick.Contract.Examples
