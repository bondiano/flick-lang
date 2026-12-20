/-!
# Source ownership, callable cardinality, bounded loans, and atomic handoff

Mechanization of Flick's source-level ownership layer (`#565`, `OWN-13`),
separate from Phase M's reference-counting memory IR (`Formal/Memory*.lean`).

Proves:
1. Preservation of unique ownership authority and loan invariants under steps.
2. Non-duplication of `!Dup` (`affine` / `linear`) bindings and `Once` cardinality.
3. Obligation accounting on scope exit for `!Discard` (`linear`) bindings.
4. Loan confinement (no escape of region `r`, no move/discharge while loaned,
   mutual exclusion of exclusive loans).
5. Atomic transfer and cancellation/cleanup handoff (no unowned interval and
   no competing cleanup authority).
-/
namespace Flick.Ownership

/-- Source-level ownership permissions derived from `Dup` and `Discard`. -/
inductive Permission where
  | unrestricted
  | affine
  | linear
  deriving DecidableEq, Repr

def Permission.allowsDup : Permission → Bool
  | .unrestricted => true
  | .affine | .linear => false

def Permission.allowsDiscard : Permission → Bool
  | .unrestricted | .affine => true
  | .linear => false

/-- Structural meet of two permissions: a product has a permission only when both parts do. -/
def Permission.meet : Permission → Permission → Permission
  | .linear, _ | _, .linear => .linear
  | .affine, _ | _, .affine => .affine
  | .unrestricted, .unrestricted => .unrestricted

/-- Callable / deferred-computation cardinality. -/
inductive Cardinality where
  | reusable
  | once
  deriving DecidableEq, Repr

/-- Core ownership types. -/
inductive Ty where
  | scalar
  | owner (p : Permission)
  | pair (a b : Ty)
  | fn (card : Cardinality) (arg ret : Ty)
  | loan (region : Nat) (inner : Ty)
  deriving DecidableEq, Repr

/-- Derived source permission of a type (`Once` is linear; reusable arrows are unrestricted). -/
def Ty.perm : Ty → Permission
  | .scalar => .unrestricted
  | .owner p => p
  | .pair a b => a.perm.meet b.perm
  | .fn .reusable _ _ => .unrestricted
  | .fn .once _ _ => .linear
  | .loan _ _ => .unrestricted

/-- Whether a type mentions a bounded loan region `r`. -/
def Ty.mentionsLoan (r : Nat) : Ty → Bool
  | .scalar | .owner _ => false
  | .pair a b | .fn _ a b => a.mentionsLoan r || b.mentionsLoan r
  | .loan r' inner => decide (r = r') || inner.mentionsLoan r

/-- A callback return type is loan-confined when it never mentions the callback's region `r`. -/
def LoanConfined (r : Nat) (ret : Ty) : Prop :=
  ret.mentionsLoan r = false

/-- Path-sensitive usage state of a local binding. -/
inductive MoveState where
  | live
  | moved
  | borrowed (exclusive : Bool) (region : Nat)
  /-- An exclusive loan of a field of the binding is live: the binding is
  frozen, whatever its permission, until the loan ends. -/
  | lending (region : Nat)
  deriving DecidableEq, Repr

structure Binding where
  id : Nat
  ty : Ty
  state : MoveState
  deriving DecidableEq, Repr

/-- Using (moving or reading) a binding updates its state if permitted. -/
def useBinding (b : Binding) : Option Binding :=
  match b.state with
  | .live =>
    if b.ty.perm.allowsDup then some b
    else some { b with state := .moved }
  | .moved =>
    if b.ty.perm.allowsDup then some b
    else none
  | .borrowed _ _ =>
    if b.ty.perm.allowsDup then some b
    else none
  | .lending _ => none

/-- What a loan lends of a binding: the binding itself (`[]`), or the field
its path of field indices reaches. -/
abbrev Place := List Nat

/-- The state a loan of `place` leaves its binding in. A loan of a field
lends it in place, so an exclusive one freezes the whole binding; a shared
one leaves it readable. -/
def loanState (exclusive : Bool) (region : Nat) : Place → MoveState
  | [] => .borrowed exclusive region
  | _ :: _ => if exclusive then .lending region else .borrowed false region

/-- Entering a bounded synchronous borrow of `place` in a binding. -/
def borrowBinding (exclusive : Bool) (region : Nat) (place : Place) (b : Binding) :
    Option Binding :=
  match b.state with
  | .live => some { b with state := loanState exclusive region place }
  | .borrowed false _ =>
    if exclusive then none
    else some { b with state := .borrowed false region }
  | .borrowed true _ | .lending _ | .moved => none

/-- Scope exit requires every `!Discard` binding to have been moved/consumed. -/
def Binding.exitOk (b : Binding) : Bool :=
  b.ty.perm.allowsDiscard || decide (b.state = .moved)

def ScopeExitOk (env : List Binding) : Prop :=
  ∀ b ∈ env, b.exitOk = true

/-- Callable capture admission: capturing a `!Dup` type requires `once` cardinality. -/
def captureAdmitted (card : Cardinality) (captured : Ty) : Bool :=
  captured.perm.allowsDup || decide (card = .once)

/-- Reusable callables convert safely into `once` callables. -/
def coerceCallable : Cardinality → Cardinality → Bool
  | .reusable, .reusable => true
  | .reusable, .once => true
  | .once, .once => true
  | .once, .reusable => false

/-- Single authoritative owner of a runtime resource handle. -/
inductive Authority where
  | caller
  | task
  | channel
  | deferCleanup
  | errdeferArmed
  | discharged
  deriving DecidableEq, Repr

/-- Active synchronous loans on a resource: list of `(region, exclusive)`. -/
structure Resource where
  id : Nat
  perm : Permission
  authority : Authority
  loans : List (Nat × Bool)
  deriving DecidableEq, Repr

/-- Loan mutual exclusion invariant for one resource. -/
def LoansValid (loans : List (Nat × Bool)) : Prop :=
  ∀ r, (r, true) ∈ loans → loans = [(r, true)]

/-- Resource well-formedness: loans exist only while caller-owned and respect exclusion. -/
def Resource.wellFormed (res : Resource) : Prop :=
  LoansValid res.loans ∧ (res.loans ≠ [] → res.authority = .caller)

/-- Single-resource atomic transitions (ownership transfer, loans, cleanup, cancellation). -/
inductive Step : Resource → Resource → Prop where
  | enterSharedLoan {res : Resource} {r : Nat}
      (hauth : res.authority = .caller)
      (hnoExcl : ∀ r', (r', true) ∉ res.loans) :
      Step res { res with loans := (r, false) :: res.loans }
  | enterExclusiveLoan {res : Resource} {r : Nat}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with loans := [(r, true)] }
  | exitLoan {res : Resource} {r : Nat} {excl : Bool} {rest : List (Nat × Bool)}
      (hloans : res.loans = (r, excl) :: rest) :
      Step res { res with loans := rest }
  | transferToTask {res : Resource}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with authority := .task }
  | transferToChannel {res : Resource}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with authority := .channel }
  | channelAccept {res : Resource}
      (hauth : res.authority = .channel)
      (hempty : res.loans = []) :
      Step res { res with authority := .discharged }
  | channelRejectOrCancel {res : Resource}
      (hauth : res.authority = .channel)
      (hempty : res.loans = []) :
      Step res { res with authority := .caller }
  | transferToDefer {res : Resource}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with authority := .deferCleanup }
  | armErrdefer {res : Resource}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with authority := .errdeferArmed }
  | errdeferDisarmNormal {res : Resource}
      (hauth : res.authority = .errdeferArmed)
      (hempty : res.loans = []) :
      Step res { res with authority := .caller }
  | errdeferTriggerAbnormal {res : Resource}
      (hauth : res.authority = .errdeferArmed)
      (hempty : res.loans = []) :
      Step res { res with authority := .discharged }
  | runCleanup {res : Resource}
      (hauth : res.authority = .deferCleanup ∨ res.authority = .task)
      (hempty : res.loans = []) :
      Step res { res with authority := .discharged }
  | dischargeCaller {res : Resource}
      (hauth : res.authority = .caller)
      (hempty : res.loans = []) :
      Step res { res with authority := .discharged }

/-- Multi-step transition relation. -/
inductive Steps : Resource → Resource → Prop where
  | refl (res : Resource) : Steps res res
  | tail {a b c : Resource} : Step a b → Steps b c → Steps a c

/-! ## Theorem 1: Preservation of resource well-formedness -/

theorem Step.preserves_wellFormed {a b : Resource}
    (hwf : a.wellFormed) (hstep : Step a b) : b.wellFormed := by
  cases hstep with
  | enterSharedLoan hauth hnoExcl =>
    refine ⟨?_, ?_⟩
    · intro r hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead
      · exact False.elim (hnoExcl r htail)
    · intro _
      exact hauth
  | enterExclusiveLoan hauth _ =>
    refine ⟨?_, ?_⟩
    · intro r hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      rfl
    · intro _
      exact hauth
  | exitLoan hloans =>
    rcases hwf with ⟨hvalid, hcaller⟩
    refine ⟨?_, ?_⟩
    · intro r hmem
      have hmem' : (r, true) ∈ a.loans := by
        rw [hloans]
        exact List.mem_cons_of_mem _ hmem
      have hsingle := hvalid r hmem'
      rw [hloans] at hsingle
      cases hsingle
      simp at hmem
    · intro hne
      apply hcaller
      rw [hloans]
      exact List.cons_ne_nil _ _
  | transferToTask _ hempty
  | transferToChannel _ hempty
  | channelAccept _ hempty
  | channelRejectOrCancel _ hempty
  | transferToDefer _ hempty
  | armErrdefer _ hempty
  | errdeferDisarmNormal _ hempty
  | errdeferTriggerAbnormal _ hempty
  | runCleanup _ hempty
  | dischargeCaller _ hempty =>
    refine ⟨?_, ?_⟩
    · intro r hmem
      rw [hempty] at hmem
      cases hmem
    · intro hne
      exact False.elim (hne hempty)

theorem Steps.preserves_wellFormed {a b : Resource}
    (hwf : a.wellFormed) (hsteps : Steps a b) : b.wellFormed := by
  induction hsteps with
  | refl => exact hwf
  | tail hstep _ ih => exact ih (hstep.preserves_wellFormed hwf)

/-! ## Theorem 2: Non-duplication and callable cardinality -/

theorem no_double_move_non_dup (b : Binding)
    (hnonDup : b.ty.perm.allowsDup = false)
    (hlive : b.state = .live) :
    ∃ b', useBinding b = some b' ∧ b'.state = .moved ∧ useBinding b' = none := by
  refine ⟨{ b with state := .moved }, ?_, rfl, ?_⟩
  · simp [useBinding, hlive, hnonDup]
  · simp [useBinding, hnonDup]

theorem once_callable_blocks_reusable (captured : Ty)
    (hnonDup : captured.perm.allowsDup = false) :
    captureAdmitted .reusable captured = false ∧
    captureAdmitted .once captured = true := by
  simp [captureAdmitted, hnonDup]

theorem reusable_widens_to_once_only :
    coerceCallable .reusable .once = true ∧
    coerceCallable .once .reusable = false := by
  decide

/-! ## Theorem 3: Obligation accounting on scope exit -/

theorem obligation_accounting_scope_exit (env : List Binding)
    (hok : ScopeExitOk env) :
    ∀ b ∈ env, b.ty.perm.allowsDiscard = false → b.state = .moved := by
  intro b hmem hlin
  have hb := hok b hmem
  simp [Binding.exitOk, hlin] at hb
  exact hb

theorem unconsumed_linear_fails_exit (b : Binding) (env : List Binding)
    (hmem : b ∈ env)
    (hlin : b.ty.perm.allowsDiscard = false)
    (hlive : b.state = .live) :
    ¬ ScopeExitOk env := by
  intro hok
  have hmoved := obligation_accounting_scope_exit env hok b hmem hlin
  rw [hlive] at hmoved
  cases hmoved

/-! ## Theorem 4: Loan confinement -/

theorem loan_blocks_move_and_discharge {a b : Resource}
    (hloaned : a.loans ≠ []) (hstep : Step a b) :
    b.authority = a.authority := by
  cases hstep with
  | enterSharedLoan | enterExclusiveLoan | exitLoan => rfl
  | transferToTask _ hempty
  | transferToChannel _ hempty
  | channelAccept _ hempty
  | channelRejectOrCancel _ hempty
  | transferToDefer _ hempty
  | armErrdefer _ hempty
  | errdeferDisarmNormal _ hempty
  | errdeferTriggerAbnormal _ hempty
  | runCleanup _ hempty
  | dischargeCaller _ hempty =>
    exact False.elim (hloaned hempty)

theorem exclusive_loan_blocks_nested_borrow (b : Binding) (r1 r2 : Nat) (excl : Bool)
    (place : Place) (hbor : b.state = .borrowed true r1) :
    borrowBinding excl r2 place b = none := by
  simp [borrowBinding, hbor]

theorem shared_loan_allows_nested_shared_blocks_exclusive (b : Binding) (r1 r2 : Nat)
    (place : Place) (hbor : b.state = .borrowed false r1) :
    borrowBinding true r2 place b = none ∧
    borrowBinding false r2 place b = some { b with state := .borrowed false r2 } := by
  simp [borrowBinding, hbor]

/-- An exclusive loan of a field freezes its binding, a duplicable view
included: the binding is neither used nor lent again until the loan ends. -/
theorem field_loan_freezes_binding (b b' : Binding) (r f : Nat) (path : Place)
    (hloan : borrowBinding true r (f :: path) b = some b') :
    useBinding b' = none ∧ ∀ excl r' place, borrowBinding excl r' place b' = none := by
  unfold borrowBinding at hloan
  split at hloan <;> first | simp at hloan | skip
  cases hloan
  exact ⟨by simp [useBinding, loanState], fun _ _ _ => by simp [borrowBinding, loanState]⟩

/-- A shared loan of a field leaves a duplicable binding readable and lends
it again only shared. -/
theorem shared_field_loan_keeps_binding_readable (b b' : Binding) (r f : Nat) (path : Place)
    (hdup : b.ty.perm.allowsDup = true)
    (hloan : borrowBinding false r (f :: path) b = some b') :
    useBinding b' = some b' ∧ ∀ r' place, borrowBinding true r' place b' = none := by
  unfold borrowBinding at hloan
  split at hloan <;> first | simp at hloan | skip
  all_goals
    cases hloan
    exact ⟨by simp [useBinding, loanState, hdup], fun _ _ => by simp [borrowBinding, loanState]⟩

theorem loan_confined_excludes_handle (r : Nat) (inner : Ty) :
    ¬ LoanConfined r (.loan r inner) := by
  simp [LoanConfined, Ty.mentionsLoan]

/-! ## Theorem 5: Atomic transfer and cancellation/cleanup handoff -/

theorem channel_handoff_atomic_no_competing_cleanup (id : Nat) (p : Permission) :
    let init : Resource := ⟨id, p, .caller, []⟩
    let pending : Resource := ⟨id, p, .channel, []⟩
    let accepted : Resource := ⟨id, p, .discharged, []⟩
    Step init pending ∧
    Step pending accepted ∧
    Step pending init ∧
    (∀ next, Step pending next → next.authority ≠ .deferCleanup ∧ next.authority ≠ .errdeferArmed) := by
  refine ⟨.transferToChannel rfl rfl, .channelAccept rfl rfl, .channelRejectOrCancel rfl rfl, ?_⟩
  intro next hstep
  cases hstep with
  | enterSharedLoan hauth _ | enterExclusiveLoan hauth _
  | transferToTask hauth _ | transferToChannel hauth _
  | transferToDefer hauth _ | armErrdefer hauth _
  | errdeferDisarmNormal hauth _ | errdeferTriggerAbnormal hauth _
  | dischargeCaller hauth _ => cases hauth
  | exitLoan hloans => cases hloans
  | runCleanup hauth _ =>
    rcases hauth with h | h <;> cases h
  | channelAccept _ _ => exact ⟨by simp, by simp⟩
  | channelRejectOrCancel _ _ => exact ⟨by simp, by simp⟩

theorem errdefer_blocks_competing_defer (id : Nat) (p : Permission) :
    let armed : Resource := ⟨id, p, .errdeferArmed, []⟩
    ∀ next, Step armed next → next.authority ≠ .deferCleanup := by
  intro armed next hstep
  cases hstep with
  | enterSharedLoan hauth _ | enterExclusiveLoan hauth _
  | transferToTask hauth _ | transferToChannel hauth _
  | channelAccept hauth _ | channelRejectOrCancel hauth _
  | transferToDefer hauth _ | armErrdefer hauth _
  | dischargeCaller hauth _ => cases hauth
  | exitLoan hloans => cases hloans
  | runCleanup hauth _ =>
    rcases hauth with h | h <;> cases h
  | errdeferDisarmNormal _ _ => simp
  | errdeferTriggerAbnormal _ _ => simp

end Flick.Ownership
