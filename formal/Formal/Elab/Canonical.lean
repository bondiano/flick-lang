import Formal.Elab.Sections

/-!
# Canonical rewrites: strict descent, a fixed point, and the witnesses (elaboration.md §1.5)

T097 (`flick-core/src/types/lints/canonical.rs`) replaces a function by a shorter form only when
the form costs strictly less: fewer tokens, or as many and an earlier family (reference,
accessor, bare operator, partial application, operator section, application hole, anonymous
section, numbered section, composition, lambda). `flick fmt` and `flick check --fix` repeat the
rewrites until none applies (`flick-core/src/fmt/canonical.rs`).

- `Cost.wf`: the cost order is well-founded, so a chain of rewrites each strictly cheaper is
  finite (`Rewriting.wf`), and the repeated rewriting ends (`settle`) in a form no rewrite
  applies to (`settle_normal`); making it again changes nothing (`settle_idem`).
- `settle_equiv`: when each rewrite keeps the meaning, as an equivalence relation states it, so
  does the whole run.
- `Witness`: the forms T097 writes, each with the precondition the compiler checks before it
  writes it. A desugaring witness is the same term as the function it replaces
  (`Witness.desugars`), so its equivalence is equality. A witness that drops the function
  around a call needs the call's operands to be values (`Witness.Safe`); an operand that is a
  call would run once, when the function is made, instead of at each call, and is rejected
  (`unsafe_rejected`, `unsafe_runs_early`). The contextual equivalence of a safe reference or
  partial application is `Flick.Equiv.eta` (a variable or a value, `Formal/Equiv/Eta.lean`),
  `eta_glob` and `eta_glob_app` (a top-level function, `Formal/Equiv/EtaGlob.lean`) and
  `eta_meth` (a method of an instance without premises, `Formal/Equiv/EtaMeth.lean`) and
  `eta_meth_inst` (with premises, `Formal/Equiv/EtaInst.lean`).
-/

namespace Flick.Elab

/-- `(t, r) < (t', r')`: fewer tokens, or as many and an earlier family. -/
def Cost.Lt : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

theorem Cost.wf : WellFounded Cost.Lt := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Rewrites on `α`, each to a strictly cheaper form. -/
structure Rewriting (α : Type) where
  step : α → α → Prop
  cost : α → Nat × Nat
  descends : ∀ {a b}, step a b → Cost.Lt (cost b) (cost a)

variable {α : Type}

/-- **No chain of rewrites is infinite.** -/
theorem Rewriting.wf (R : Rewriting α) : WellFounded (fun b a => R.step a b) :=
  Subrelation.wf (fun h => R.descends h) (InvImage.wf R.cost Cost.wf)

/-- The rewriting of `fmt/canonical.rs`: `next` chooses a rewrite of a form, if one applies,
and the rewriting repeats until none does. -/
noncomputable def Rewriting.settle (R : Rewriting α) (next : α → Option α)
    (hnext : ∀ {a b}, next a = some b → R.step a b) : α → α :=
  R.wf.fix fun a ih =>
    match h : next a with
    | none => a
    | some b => ih b (hnext h)

variable (R : Rewriting α) (next : α → Option α) (hnext : ∀ {a b}, next a = some b → R.step a b)

theorem Rewriting.settle_eq (a : α) :
    R.settle next hnext a = match next a with
      | none => a
      | some b => R.settle next hnext b := by
  unfold Rewriting.settle
  rw [WellFounded.fix_eq]
  split <;> simp_all

/-- A form no rewrite applies to is its own fixed point. -/
theorem Rewriting.settle_none {a : α} (h : next a = none) : R.settle next hnext a = a := by
  rw [R.settle_eq next hnext, h]

/-- **The rewriting ends in a form no rewrite applies to.** -/
theorem Rewriting.settle_normal (a : α) : next (R.settle next hnext a) = none := by
  induction a using R.wf.induction with
  | _ a ih =>
    rw [R.settle_eq next hnext]
    match h : next a with
    | none => simp [h]
    | some b => simpa [h] using ih b (hnext h)

/-- **Rewriting a canonical form again changes nothing.** -/
theorem Rewriting.settle_idem (a : α) :
    R.settle next hnext (R.settle next hnext a) = R.settle next hnext a :=
  R.settle_none next hnext (R.settle_normal next hnext a)

/-- **What each rewrite keeps, the whole rewriting keeps**: for a reflexive and transitive
relation `E` that every rewrite stays in. -/
theorem Rewriting.settle_equiv (E : α → α → Prop) (refl : ∀ a, E a a)
    (trans : ∀ {a b c}, E a b → E b c → E a c) (hstep : ∀ {a b}, R.step a b → E a b)
    (a : α) : E a (R.settle next hnext a) := by
  induction a using R.wf.induction with
  | _ a ih =>
    rw [R.settle_eq next hnext]
    match h : next a with
    | none => simpa [h] using refl a
    | some b => simpa [h] using trans (hstep (hnext h)) (ih b (hnext h))

/-! ## Witnesses -/

mutual
/-- A source term evaluating which runs nothing: a variable, a constant, a method, a
constructor, a λ, or a constructor applied to such values. -/
def Exp.IsValue : Exp → Prop
  | .var _ | .meth _ | .const _ | .con _ | .lam _ => True
  | .app f a => f.IsConApp ∧ a.IsValue
  | _ => False

/-- A constructor, applied to values. -/
def Exp.IsConApp : Exp → Prop
  | .con _ => True
  | .app f a => f.IsConApp ∧ a.IsValue
  | _ => False
end

/-- What T097 writes for a function: the function (`before`) and the form (`after`). -/
inductive Witness where
  /-- a section, an accessor or an application hole: the function written with holes -/
  | desugar (n : Nat) (b : HExp)
  /-- `fun x -> f x` written `f` -/
  | reference (f : Exp)
  /-- `fun x -> f a x` written `f a` -/
  | partial_ (f a : Exp)

/-- The function the witness replaces. -/
def Witness.before : Witness → Exp
  | .desugar n b => lams n (b.fill n 0)
  | .reference f => .lam (.app (f.rename Nat.succ) (.var 0))
  | .partial_ f a => .lam (.app (.app (f.rename Nat.succ) (a.rename Nat.succ)) (.var 0))

/-- The form the witness writes. -/
def Witness.after : Witness → Exp
  | .desugar n b => elabSec n b
  | .reference f => f
  | .partial_ f a => .app f a

/-- The precondition the compiler checks (`canonical/forwarding.rs` `made_by_nothing`): a
desugaring needs none; a reference or a partial application needs a callee and arguments whose
evaluation runs nothing, so that making the form runs nothing, as making the function does. -/
def Witness.Safe : Witness → Prop
  | .desugar _ _ => True
  | .reference f => f.IsValue
  | .partial_ f a => f.IsValue ∧ a.IsValue

/-- **A desugaring witness is the function it replaces**: the same term, so every typing,
elaboration and run of one is the other's. -/
theorem Witness.desugars (n : Nat) (b : HExp) :
    (Witness.desugar n b).after = (Witness.desugar n b).before := by
  simp [Witness.after, Witness.before, elabSec]

/-- The witness the compiler must not write: `fun x -> f (count ()) x` as `f (count ())`. -/
def unsafeWitness (f count : Nat) : Witness :=
  .partial_ (.const f) (.app (.const count) (.con 0))

/-- **The unsafe witness is rejected**: its argument is a call. -/
theorem unsafe_rejected (f count : Nat) : ¬ (unsafeWitness f count).Safe := by
  simp [unsafeWitness, Witness.Safe, Exp.IsValue, Exp.IsConApp]

/-- **Why**: the function it replaces is made without running its argument, a λ whatever the
argument, while the form it writes is a call, which runs the argument when it is made. -/
theorem unsafe_runs_early (f count : Nat) :
    (∃ b, (unsafeWitness f count).before = .lam b) ∧
      ¬ (unsafeWitness f count).after.IsValue := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp [unsafeWitness, Witness.after, Exp.IsValue, Exp.IsConApp]

end Flick.Elab
