import Formal.Elab.QuantCoherence

/-!
# Held quantified constraints and rank-2 premises: syntax

Extends the quantified calculus of `Formal.Elab.Quant` (`docs/formal/elaboration.md`,
"Statements") with what a quantified constraint may be in a signature, an instance context, or a
GADT constructor context:

- `Prem`: a premise of a quantified constraint, plain or itself quantified once (rank 2).
- `QSpec2`: a quantified constraint `∀ ᾱ. π̄ ⇒ H` whose premises are `Prem`s; `FLICK-T116` rejects
  deeper nesting, so rank 2 is the whole language.
- `HF`: a constraint form, plain or quantified; `HG`: an assumption with its provenance (`held`
  for a dictionary a matched constructor holds).
- `HInst`, `HProg`: instances whose contexts are forms, over the superclass declarations,
  structural and primitive classes and variances of a `QProg`.
- `HPath`: evidence paths that apply quantified evidence (`app`) or the quantified superclass of
  plain evidence (`base`), then project superclasses.

Superclass declarations stay those of `QProg` (plain, or quantified over plain premises).
-/

namespace Flick.Elab

/-- A premise of a quantified constraint: plain, or quantified over plain premises. -/
inductive Prem where
  | plain (c : Cn)
  | quant (qs : QSpec)
  deriving DecidableEq

/-- `∀ α₀ … α_{k-1}. π̄ ⇒ H` with premises `π̄` that may be quantified once. Bound type
variables are de Bruijn indices `0 … k-1`; outer variables are shifted by `k`. -/
structure QSpec2 where
  k : Nat
  prems : List Prem
  head : Cn
  deriving DecidableEq

/-- A constraint form: plain, or quantified. -/
inductive HF where
  | plain (c : Cn)
  | quant (qs : QSpec2)
  deriving DecidableEq

/-- An assumption in scope: its form, and whether a matched constructor holds its dictionary. -/
structure HG where
  form : HF
  held : Bool := false
  deriving DecidableEq

/-- Substitution of the outer variables of a premise. -/
def Prem.subst (θ : Nat → Ty) : Prem → Prem
  | .plain c => .plain (c.subst θ)
  | .quant qs => .quant (qs.subst θ)

/-- Capture-avoiding substitution of the outer variables of a `QSpec2`. -/
def QSpec2.subst (θ : Nat → Ty) (qs : QSpec2) : QSpec2 :=
  ⟨qs.k, qs.prems.map (·.subst (liftTy qs.k θ)), qs.head.subst (liftTy qs.k θ)⟩

/-- Substitution of the outer variables of a form. -/
def HF.subst (θ : Nat → Ty) : HF → HF
  | .plain c => .plain (c.subst θ)
  | .quant qs => .quant (qs.subst θ)

/-- Substitution of the types of an assumption; its provenance is kept. -/
def HG.subst (θ : Nat → Ty) (g : HG) : HG := ⟨g.form.subst θ, g.held⟩

/-- A quantified constraint with plain premises as a `QSpec2`. -/
def QSpec.toQ2 (qs : QSpec) : QSpec2 := ⟨qs.k, qs.premises.map .plain, qs.head⟩

/-- A premise as a form. -/
def Prem.toHF : Prem → HF
  | .plain c => .plain c
  | .quant qs => .quant qs.toQ2

/-- The premises of `qs` at `ts`, as forms. -/
def QSpec2.instPrems (qs : QSpec2) (ts : Nat → Ty) : List HF :=
  qs.prems.map fun p => (p.subst (instQ qs.k ts)).toHF

/-- The head of `qs` at `ts`. -/
def QSpec2.instHead (qs : QSpec2) (ts : Nat → Ty) : Cn :=
  qs.head.subst (instQ qs.k ts)

/-- The premises of `qs` as assumptions under its own binders; none is held. -/
def QSpec2.premGivens (qs : QSpec2) : List HG :=
  qs.prems.map fun p => ⟨p.toHF, false⟩

/-- Shift the outer types of an assumption past `k` binders. -/
def HG.shift (k : Nat) (g : HG) : HG := g.subst fun n => .var (n + k)

/-- The assumptions of a body solving `qs`: its premises, then the outer ones shifted past its
binders. -/
def QSpec2.bodyGivens (qs : QSpec2) (Δ : List HG) : List HG :=
  qs.premGivens ++ Δ.map (·.shift qs.k)

/-- An instance `instance ctx ⇒ C head` whose context entries are forms. Slot bodies index the
context dictionaries in order. -/
structure HInst where
  cls : Nat
  head : List Ty
  ctx : List HF
  slots : List QDict

/-- A program whose instances may have quantified contexts. Superclasses, structural and
primitive classes and variances are those of `base`; `base.insts` is not used. -/
structure HProg where
  base : QProg
  insts : Nat → Option HInst

/-- `H` serves `Q` under the program's variances. -/
abbrev HServes (P : HProg) (Q H : Cn) : Prop := QServes P.base Q H

/-- The constraint instance `ins` provides at `σ`. -/
def HInst.at (ins : HInst) (σ : Nat → Ty) : Cn := ⟨ins.cls, ins.head.map (·.subst σ)⟩

/-- The context of an instance as assumptions; none is held. -/
def HInst.givens (ins : HInst) : List HG := ins.ctx.map fun F => ⟨F, false⟩

/-- Evidence paths: `app d n` applies quantified evidence `d` to `n` premise dictionaries;
`base d i n` applies the quantified superclass slot `i` of plain evidence `d`; `super` and
`quant` project the plain or quantified superclass slot `i` of a path's head, the latter applied
to `n₂` more premise dictionaries after the path's own `n₁`. -/
inductive HPath where
  | app (d : QDict) (n : Nat)
  | base (d : QDict) (i : Nat) (n : Nat)
  | super (p : HPath) (i : Nat)
  | quant (p : HPath) (i : Nat) (n₁ n₂ : Nat)
  deriving DecidableEq

/-- Evaluate a path on its premise dictionaries. -/
def HPath.eval : HPath → List QDict → QDict
  | .app d _, es => qapps d es
  | .base d i _, es => qapps (.slot d i) es
  | .super p i, es => .slot (p.eval es) i
  | .quant p i n₁ _, es => qapps (.slot (p.eval (es.take n₁)) i) (es.drop n₁)

/-- Substitute dictionary variables inside a path. -/
def HPath.subst (ρ : Nat → QDict) : HPath → HPath
  | .app d n => .app (d.subst ρ) n
  | .base d i n => .base (d.subst ρ) i n
  | .super p i => .super (p.subst ρ) i
  | .quant p i n₁ n₂ => .quant (p.subst ρ) i n₁ n₂

/-- The assumption an evidence term starts from. -/
def QDict.root : QDict → Option Nat
  | .var k => some k
  | .slot d _ => d.root
  | .ap d _ => d.root
  | _ => none

/-- The assumption a path starts from. -/
def HPath.root : HPath → Option Nat
  | .app d _ => d.root
  | .base d _ _ => d.root
  | .super p _ => p.root
  | .quant p _ _ _ => p.root

/-- Evidence starting from root `r` comes from a held dictionary. -/
def HeldRoot (Δ : List HG) (r : Option Nat) : Prop :=
  ∃ k g, r = some k ∧ Δ[k]? = some g ∧ g.held = true

theorem HPath.eval_subst (ρ : Nat → QDict) (p : HPath) (es : List QDict) :
    (p.eval es).subst ρ = (p.subst ρ).eval (es.map (·.subst ρ)) := by
  induction p generalizing es with
  | app d n => simp only [HPath.eval, HPath.subst, qapps_subst]
  | base d i n => simp only [HPath.eval, HPath.subst, qapps_subst, QDict.subst]
  | super p i ih => simp only [HPath.eval, HPath.subst, QDict.subst, ih]
  | quant p i n₁ n₂ ih =>
    simp only [HPath.eval, HPath.subst, qapps_subst, QDict.subst, List.map_take, List.map_drop, ih]

end Flick.Elab
