import Formal.Revision.BodyExamples
import Formal.Revision.Compared

/-!
# What the statements about two contracts accept

`relaxed_compared` and `called_compared` go from certificates alone to all that a comparison
shows. In the second pair a clause calls a function that has a contract, and only the clauses in
front of it say that the call is allowed.

The other pairs fail. `narrowed_never` and `weakened_never`: no certificate proves a statement that
is false. `unchecked`: a statement may be accepted though **guarantee** does not hold, and both
functions keep their contracts. There a clause calls a function outside its contract for a result
that neither body returns. So the clauses have to be admitted for any result, and
`unchecked_refused` says that no certificate admits these.
-/

namespace Flick.Contract.Examples

open Flick.FixedWidth Flick.Omega Flick.Refine

/-! ## From certificates -/

theorem Accepts.of {st : Option (Program × Fn)} {cert : Cert} (h : accepts st cert = true) :
    ∃ S s, st = some (S, s) ∧ Accepts S s := by
  unfold accepts at h
  split at h
  · next p =>
    obtain ⟨c, h⟩ := ok_of_isOk h
    exact ⟨p.1, p.2, rfl, 9, 40, cert, c, h⟩
  · simp at h

/-- Whether the contract of the function named `f` is accepted. -/
def keepsAll (R : Revised) (certs : List (Name × Cert)) (f : Name) : Bool :=
  (session R.program 9 40 [] certs).any fun a => a.1 == f && a.2.isOk

theorem mem_of_keepsAll {R : Revised} {certs : List (Name × Cert)} {f : Name}
    (h : keepsAll R certs f = true) : ∃ c, (f, .ok c) ∈ session R.program 9 40 [] certs := by
  obtain ⟨⟨f', a⟩, hmem, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hok⟩ := h
  obtain ⟨c, rfl⟩ := ok_of_isOk hok
  exact ⟨c, hmem⟩

theorem kept_of {R : Revised} {certs : List (Name × Cert)} (hf : R.program.fn? 1 = some R.fn)
    (h : keepsAll R certs 1 = true) : R.Kept :=
  have ⟨_, h⟩ := mem_of_keepsAll h
  Revised.kept_of_session h hf

/-- Whether the clauses are admitted once the contracts `verified` are. -/
def admits (R : Revised) (s : Fn) (verified : List Name) (cert : Cert) : Bool :=
  (checkFn ((R.program.withData []).known 9 verified) 40 s cert).isOk

theorem acceptsIn_of {R : Revised} {s : Fn} {certs : List (Name × Cert)} {verified : List Name}
    {cert : Cert} (hv : ∀ f ∈ verified, keepsAll R certs f = true)
    (h : admits R s verified cert = true) : AcceptsIn R.program [] s :=
  have ⟨c, h⟩ := ok_of_isOk h
  ⟨9, 40, certs, verified, cert, c, fun f hf => mem_of_keepsAll (hv f hf), h⟩

/-- There are no data types to declare. -/
theorem widens_nil {P : Program} (h : P.data = []) : Widens P [] fun _ => True where
  same := ⟨fun d _ => by
      simp only [Program.decl?, h, Program.withData, List.lookup_nil]; exact .none,
    fun _ _ _ _ _ _ _ _ => trivial⟩
  types _ _ _ _ _ := trivial

/-- **Everything from certificates**, for programs without data types. -/
theorem compared_of {old new : Revised} {certs certs' : List (Name × Cert)}
    {verified verified' : List Name} {c₁ c₂ c₃ c₄ c₅ : Cert}
    (hd : old.program.data = [] ∧ new.program.data = [])
    (hf : old.program.fn? 1 = some old.fn) (hf' : new.program.fn? 1 = some new.fn)
    (h : keepsAll old certs 1 = true) (h' : keepsAll new certs' 1 = true)
    (hv : ∀ f ∈ verified, keepsAll old certs f = true)
    (hv' : ∀ f ∈ verified', keepsAll new certs' f = true)
    (h₁ : accepts (domainStatement old new) c₁ = true)
    (h₂ : admits new (new.givesUnder (resultName old new) old.needs) verified' c₂ = true)
    (h₃ : admits old (old.givesUnder (resultName old new)
      (old.needs ++ new.gives (resultName old new))) verified c₃ = true)
    (h₄ : accepts (guaranteeStatement old new) c₄ = true) (h₅ : proves old new c₅ = true) :
    old.Kept ∧ new.Kept ∧ DomainShown old new ∧ GuaranteeShown old new ∧ BodyAccepted old new :=
  have ⟨_, _, hs₁, ha₁⟩ := Accepts.of h₁
  have ⟨_, _, hs₄, ha₄⟩ := Accepts.of h₄
  have ⟨S, s, hs₅, ha₅⟩ := Accepts.of h₅
  ⟨kept_of hf h, kept_of hf' h', .accepted hs₁ ha₁,
    .accepted (widens_nil hd.1) (fun _ _ => trivial) (widens_nil hd.2) (fun _ _ => trivial)
      (acceptsIn_of hv' h₂) (acceptsIn_of hv h₃) hs₄ ha₄,
    ⟨9, S, s, hs₅, ha₅⟩⟩

/-! ## Accepted -/

/-- The combination of the facts is the fact `n`, and impossible. -/
def refute (facts : List (Nat × Int)) (n : Nat) : Leaf :=
  .omega (.derive [.comb facts] (.absurd n))

/-- `x`, for `10 <= x`, and it promises `1 <= r`. -/
def strict : Fn := func [.int] [.cmp .le (.int 10) (.var 0)] [.lam 9 (.cmp .le (.int 1) (.var 9))]
  (.var 0)
/-- `if 0 <= y then y else 0`, for `0 <= y`, and it promises `y <= r`. -/
def relaxed : Fn where
  params := [(3, .int)]
  result := .int
  requires := [.cmp .le (.int 0) (.var 3)]
  ensures := [.lam 9 (.cmp .le (.var 3) (.var 9))]
  body := .ite (.cmp .le (.int 0) (.var 3)) (.var 3) (.int 0)

theorem strict_relaxed : Comparable (side strict) (side relaxed) :=
  comparable rfl rfl (by decide) (by decide)

/-- **All obligations of a pair from their certificates.** The new contract asks less and has
another promise, which is enough for the old one. -/
theorem relaxed_shown : (side strict).Kept ∧ (side relaxed).Kept ∧
    DomainShown (side strict) (side relaxed) ∧ GuaranteeShown (side strict) (side relaxed) ∧
    BodyAccepted (side strict) (side relaxed) :=
  compared_of (certs := [(1, .leaf (refute [(2, 1), (3, 1)] 4))])
    (certs' := [(1, .branch (.leaf .trivial) (.dead (refute [(2, 1), (3, 1)] 4)))])
    (verified := []) (verified' := []) (c₁ := .leaf (refute [(2, 1), (3, 1)] 4))
    (c₂ := .leaf .trivial) (c₃ := .leaf .trivial)
    (c₄ := .leaf (refute [(4, 1), (5, 1), (6, 1)] 7))
    (c₅ := .branch (.leaf .trivial) (.dead (refute [(2, 1), (3, 1)] 4)))
    ⟨rfl, rfl⟩ rfl rfl (by decide +kernel)
    (by decide +kernel) (by simp) (by simp) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- So `strict` may be replaced wherever its contract is met. -/
theorem relaxed_compared {vals : List Val}
    (h : Allows .exact (side strict).program strict.toSpec vals) :
    ∃ v, Yields (side strict).program strict vals v ∧
      Yields (side relaxed).program relaxed vals v :=
  have ⟨h₁, h₂, h₃, h₄, h₅⟩ := relaxed_shown
  have ⟨_, ⟨v, hv, hv', _⟩, _⟩ := compared strict_relaxed h₁ h₂ h₃ h₄ h₅ h
  ⟨v, hv, hv'⟩

/-! ## A clause that calls -/

/-- `n + 1`, for `n <= 100`, and it promises `r == n + 1`. -/
def succ : Fn := func [.int] [.cmp .le (.var 0) (.int 100)]
  [.lam 9 (.cmp .eq (.var 9) (.add (.var 0) (.int 1)))] (.add (.var 0) (.int 1))
/-- `fn r -> r <= succ r` -/
def grows : Term := .lam 9 (.cmp .le (.var 9) (.app (.ref (.value 2)) (.var 9) false))
/-- `fn r -> r <= x` -/
def atMost : Term := .lam 9 (.cmp .le (.var 9) (.var 0))
/-- `x`, for `x <= n` -/
def upTo (n : Int) (ens : List Term) : Fn :=
  func [.int] [.cmp .le (.var 0) (.int n)] ens (.var 0)

/-- A function of a program that has `succ` too. -/
def withSucc (g : Fn) : Revised where
  program := { fns := [(2, succ), (1, g)] }
  fn := g
  defs := [.value 2]
  ren := id
  clauseRen := id

/-- `succ` keeps its contract: the sum is an `Int`. -/
def succCert : Cert :=
  .range ⟨refute [(0, 1), (3, 1)] 4, refute [(2, 1), (3, 1)] 4⟩ (.leaf .trivial)
/-- The call `succ x` for `x <= 10`, and what is shown behind it. -/
def succCall (after : Cert) : Cert :=
  .call 2 (.range ⟨refute [(0, 1), (3, 1)] 4, refute [(1, 1), (3, 1)] 4⟩
    (.leaf (refute [(2, 1), (3, 1)] 4))) after

/-- **A clause that is admitted under those in front of it.** `r <= succ r` calls `succ` within its
contract, for `r <= x` is promised before and `x <= 10` is asked. -/
theorem called_shown :
    let old := withSucc (upTo 10 [atMost, grows])
    let new := withSucc (upTo 20 [atMost])
    old.Kept ∧ new.Kept ∧ DomainShown old new ∧ GuaranteeShown old new ∧ BodyAccepted old new :=
  compared_of
    (certs := [(2, succCert), (1, .all [.leaf .trivial,
      succCall (.leaf (refute [(5, 1), (7, 1)] 8))])])
    (certs' := [(1, .leaf .trivial)]) (verified := [2]) (verified' := [])
    (c₁ := .leaf (refute [(2, 1), (3, 1)] 4)) (c₂ := .leaf .trivial)
    (c₃ := .call 2 (.range ⟨refute [(2, 1), (7, 1)] 8, refute [(3, 1), (7, 1)] 8⟩
      (.leaf (refute [(4, 1), (5, 1), (7, 1)] 8))) (.leaf .trivial))
    (c₄ := .all [.leaf (refute [(5, 1), (6, 1)] 7), .leaf .trivial]) (c₅ := .leaf .trivial)
    ⟨rfl, rfl⟩ rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Refused -/

theorem allows_int {P : Program} {g : Spec} {r : Term} {n : Int}
    (hn : -2147483648 ≤ n ∧ n ≤ 2147483647) (hp : g.params.map (·.2) = [.int])
    (hr : g.requires = [r])
    (h : compute P 9 (.term .exact (g.env [.int n]) r) = some (.bool true)) :
    Allows .exact P g [.int n] :=
  ⟨hp ▸ ⟨hasTy_int hn, trivial⟩, fun q hq => by
    obtain rfl := List.mem_singleton.mp (hr ▸ hq); exact run h⟩

/-- **No certificate proves that a narrower contract allows what the old one did**: `5` is lost. -/
theorem narrowed_never (cert : Cert) :
    accepts (domainStatement (side relaxed) (side strict)) cert = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨_, _, hst, hs⟩ := Accepts.of h
  obtain ⟨hold, hnew, -⟩ := relaxed_shown
  have hT : Comparable (side relaxed) (side strict) :=
    comparable rfl rfl (by decide) (by decide)
  have := (DomainShown.accepted hst hs).domain hT hnew hold [.int 5]
    (allows_int (by decide) rfl rfl rfl)
  exact not_run (v := .bool false) rfl (by simp) (this.2 _ (.head _))

/-- `x`, for `x <= 10`, and it promises nothing. -/
def quiet : Revised := withSucc (upTo 10 [])
/-- The same body, and the promise `r <= succ r`. -/
def growing : Revised := withSucc (upTo 10 [grows])

/-- **An accepted statement, two functions that keep their contracts, and a promise that is
lost.** Over the integers `r <= r + 1` is true. The largest `Int` is no result of either body, but
one that the new contract allows, and there `succ` wraps. -/
theorem unchecked :
    growing.Kept ∧ quiet.Kept ∧ accepts (guaranteeStatement growing quiet) (.leaf .trivial) ∧
    ¬ Guarantee .exact growing.program quiet.program growing.fn.toSpec quiet.fn.toSpec := by
  refine ⟨kept_of (certs := [(2, succCert), (1, succCall (.leaf (refute [(5, 1), (7, 1)] 8)))]) rfl
    (by decide +kernel), kept_of (certs := [(1, .leaf .trivial)]) rfl (by decide +kernel),
    by decide +kernel, fun h => ?_⟩
  obtain ⟨f, hf, h⟩ := h [.int 0] (.int 2147483647) (allows_int (by decide) rfl rfl rfl)
    (hasTy_int (by decide)) (fun _ h => absurd h List.not_mem_nil) grows (.head _)
  cases hf
  exact not_run (v := .bool false) rfl (by simp) h

/-- **So no certificate admits the old promise for any result.** -/
theorem unchecked_refused : ¬ AcceptsIn growing.program []
    (growing.givesUnder (resultName growing quiet)
      (growing.needs ++ quiet.gives (resultName growing quiet))) := fun hadm => by
  obtain ⟨hold, hnew, hst, hne⟩ := unchecked
  obtain ⟨_, _, hst, hs⟩ := Accepts.of hst
  have hT : Comparable growing quiet := comparable rfl rfl (by decide) (by decide)
  exact hne (guarantee_of_statement hT
    (fun _ _ => trivial) (fun _ _ => trivial) (widens_nil rfl) (widens_nil rfl) hold.admitted
    ((acceptsIn_of (R := quiet) (certs := []) (verified := []) (cert := .leaf .trivial) (by simp)
      (by decide +kernel)).admitted (widens_nil rfl)) (hadm.admitted (widens_nil rfl)) hst hs.meets)

end Flick.Contract.Examples
