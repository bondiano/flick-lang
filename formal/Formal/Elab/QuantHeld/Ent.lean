import Formal.Elab.QuantHeld.Syntax

/-!
# Held quantified constraints: closure, entailment and the strict relation

- `HClo`: plain assumptions and their plain superclasses.
- `HCloQ`: quantified evidence at an instantiation: quantified assumptions, quantified
  superclasses of plain evidence, and plain or quantified superclasses of a quantified head.
  Each step is stated at the types its binders are instantiated with, so composing binders of a
  quantified superclass of a quantified head needs no de Bruijn arithmetic.
- `HEnt`: declarative entailment of forms. A quantified wanted is solved by a dictionary lambda
  over its premises (`lam`) or by a quantified assumption of the same form (`qdirect`); instance
  contexts may hold quantified entries.
- `StrictHEnt`: the strict relation: precedence and overlap rejection as `StrictQEnt`, plus
  `FLICK-T115`: evidence from a held dictionary is used only when it is the only candidate.
-/

namespace Flick.Elab

/-- Plain closure: plain assumptions and their transitive plain superclasses. -/
inductive HClo (P : HProg) (Δ : List HG) : QDict → Cn → Prop
  | given {k g c} : Δ[k]? = some g → g.form = .plain c → HClo P Δ (.var k) c
  | super {d c i S} : HClo P Δ d c → P.base.plainSuper c i = some S → HClo P Δ (.slot d i) S

/-- Quantified evidence `p` that, given dictionaries for the premise forms `Ps`, yields a
dictionary for `H`. -/
inductive HCloQ (P : HProg) (Δ : List HG) : HPath → List HF → Cn → Prop
  | given {k g qs ts} : Δ[k]? = some g → g.form = .quant qs →
      HCloQ P Δ (.app (.var k) qs.prems.length) (qs.instPrems ts) (qs.instHead ts)
  | ofPlain {d c i qs ts} : HClo P Δ d c → P.base.quantSuper c i = some qs →
      HCloQ P Δ (.base d i qs.premises.length) (qs.instPremises ts |>.map .plain)
        (qs.instHead ts)
  | plainSuper {p Ps H i S} : HCloQ P Δ p Ps H → P.base.plainSuper H i = some S →
      HCloQ P Δ (.super p i) Ps S
  | quantSuper {p Ps H i qs ts} : HCloQ P Δ p Ps H → P.base.quantSuper H i = some qs →
      HCloQ P Δ (.quant p i Ps.length qs.premises.length)
        (Ps ++ (qs.instPremises ts |>.map .plain)) (qs.instHead ts)

/-- Declarative entailment `Δ ⊩ F̄ ⇝ d̄` of constraint forms. -/
inductive HEnt (P : HProg) : List HG → List HF → List QDict → Prop
  | nil {Δ} : HEnt P Δ [] []
  | cons {Δ F d Fs ds} : HEnt P Δ [F] [d] → HEnt P Δ Fs ds → HEnt P Δ (F :: Fs) (d :: ds)
  | given {Δ Q H d} : HClo P Δ d H → HServes P Q H → HEnt P Δ [.plain Q] [d]
  | qgiven {Δ Q p Ps H es} : HCloQ P Δ p Ps H → HServes P Q H → HEnt P Δ Ps es →
      HEnt P Δ [.plain Q] [p.eval es]
  | prim {Δ Q p} : P.base.primC Q.cls = true → P.base.prims Q = some p →
      HEnt P Δ [.plain Q] [.prim p Q]
  | strct {Δ C τ ts ds} : P.base.structC C = true → P.base.fields τ = some ts →
      HEnt P Δ (ts.map fun t => .plain ⟨C, [t]⟩) ds →
      HEnt P Δ [.plain ⟨C, [τ]⟩] [qapps (.strct C τ) ds]
  | inst {Δ Q I ins σ ds} : P.insts I = some ins → HServes P Q (ins.at σ) →
      HEnt P Δ (ins.ctx.map (·.subst σ)) ds → HEnt P Δ [.plain Q] [qapps (.inst I) ds]
  | lam {Δ qs b} : HEnt P (qs.bodyGivens Δ) [.plain qs.head] [b] →
      HEnt P Δ [.quant qs] [.lam qs.prems.length b]
  | qdirect {Δ k g qs} : Δ[k]? = some g → g.form = .quant qs → HEnt P Δ [.quant qs] [.var k]

/-! ### The strict relation -/

/-- Some plain closure evidence serves `Q`. -/
def AtomicServes (P : HProg) (Δ : List HG) (Q : Cn) : Prop :=
  ∃ d H, HClo P Δ d H ∧ HServes P Q H

/-- Some quantified evidence serves `Q`. -/
def QuantServes (P : HProg) (Δ : List HG) (Q : Cn) : Prop :=
  ∃ p Ps H, HCloQ P Δ p Ps H ∧ HServes P Q H

/-- Some instance serves `Q`. -/
def InstServes (P : HProg) (Q : Cn) : Prop :=
  ∃ I ins σ, P.insts I = some ins ∧ HServes P Q (ins.at σ)

/-- A structural instance matches `Q`. -/
def StructServes (P : HProg) (Q : Cn) : Prop :=
  ∃ C τ ts, Q = ⟨C, [τ]⟩ ∧ P.base.structC C = true ∧ P.base.fields τ = some ts

/-- `FLICK-T115` for plain evidence `d`: if it starts from a held dictionary, no other plain or
quantified evidence, instance or structural instance serves `Q`. -/
def HeldAlone (P : HProg) (Δ : List HG) (Q : Cn) (d : QDict) : Prop :=
  HeldRoot Δ d.root →
    (∀ d' H', HClo P Δ d' H' → HServes P Q H' → d' = d) ∧ ¬ QuantServes P Δ Q ∧
      ¬ InstServes P Q ∧ ¬ StructServes P Q

/-- `FLICK-T115` for quantified evidence `p`: if it starts from a held dictionary, no other
evidence, instance or structural instance serves `Q`. -/
def HeldAloneQ (P : HProg) (Δ : List HG) (Q : Cn) (p : HPath) : Prop :=
  HeldRoot Δ p.root →
    (∀ p' Ps' H', HCloQ P Δ p' Ps' H' → HServes P Q H' → p' = p) ∧
      ¬ InstServes P Q ∧ ¬ StructServes P Q

/-- Quantified evidence may not overlap an instance or a structural instance. -/
def StrictQuantOkH (P : HProg) (Δ : List HG) (Q : Cn) : Prop :=
  (QuantServes P Δ Q → ¬ InstServes P Q) ∧ (QuantServes P Δ Q → ¬ StructServes P Q)

/-- Entailment under the strict policy: plain assumptions and primitives take precedence,
quantified evidence may not overlap instances, and evidence from a held dictionary is used only
when nothing else serves (`FLICK-T115`). -/
inductive StrictHEnt (P : HProg) : List HG → List HF → List QDict → Prop
  | nil {Δ} : StrictHEnt P Δ [] []
  | cons {Δ F d Fs ds} : StrictHEnt P Δ [F] [d] → StrictHEnt P Δ Fs ds →
      StrictHEnt P Δ (F :: Fs) (d :: ds)
  | given {Δ Q H d} : HClo P Δ d H → HServes P Q H → HeldAlone P Δ Q d →
      StrictHEnt P Δ [.plain Q] [d]
  | qgiven {Δ Q p Ps H es} : ¬ AtomicServes P Δ Q → P.base.primC Q.cls = false →
      StrictQuantOkH P Δ Q → HCloQ P Δ p Ps H → HServes P Q H → HeldAloneQ P Δ Q p →
      StrictHEnt P Δ Ps es → StrictHEnt P Δ [.plain Q] [p.eval es]
  | prim {Δ Q p} : P.base.primC Q.cls = true → P.base.prims Q = some p →
      StrictHEnt P Δ [.plain Q] [.prim p Q]
  | strct {Δ C τ ts ds} : ¬ AtomicServes P Δ ⟨C, [τ]⟩ → P.base.primC C = false →
      StrictQuantOkH P Δ ⟨C, [τ]⟩ → P.base.structC C = true → P.base.fields τ = some ts →
      StrictHEnt P Δ (ts.map fun t => .plain ⟨C, [t]⟩) ds →
      StrictHEnt P Δ [.plain ⟨C, [τ]⟩] [qapps (.strct C τ) ds]
  | inst {Δ Q I ins σ ds} : ¬ AtomicServes P Δ Q → P.base.primC Q.cls = false →
      StrictQuantOkH P Δ Q → P.insts I = some ins → HServes P Q (ins.at σ) →
      StrictHEnt P Δ (ins.ctx.map (·.subst σ)) ds → StrictHEnt P Δ [.plain Q] [qapps (.inst I) ds]
  | lam {Δ qs b} : StrictHEnt P (qs.bodyGivens Δ) [.plain qs.head] [b] →
      StrictHEnt P Δ [.quant qs] [.lam qs.prems.length b]
  | qdirect {Δ k g qs} : Δ[k]? = some g → g.form = .quant qs →
      (g.held = true → ∀ k' g', Δ[k']? = some g' → g'.form = .quant qs → k' = k) →
      StrictHEnt P Δ [.quant qs] [.var k]

theorem StrictHEnt.toHEnt {P : HProg} {Δ : List HG} {Fs : List HF} {ds : List QDict}
    (h : StrictHEnt P Δ Fs ds) : HEnt P Δ Fs ds := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc hs _ => exact .given hc hs
  | qgiven _ _ _ hq hs _ _ ih => exact .qgiven hq hs ih
  | prim hp hpr => exact .prim hp hpr
  | strct _ _ _ hC hf _ ih => exact .strct hC hf ih
  | inst _ _ _ hI hs _ ih => exact .inst hI hs ih
  | lam _ ih => exact .lam ih
  | qdirect hk hf _ => exact .qdirect hk hf

/-- **`FLICK-T115` in the strict relation**: when a strict derivation solves `Q` with plain
evidence `d` that serves `Q` and starts from a held dictionary, no other plain evidence serves
`Q`. -/
theorem StrictHEnt.held_alone {P : HProg} {Δ : List HG} {Q H : Cn} {d : QDict}
    (h : StrictHEnt P Δ [.plain Q] [d]) (hc : HClo P Δ d H) (hs : HServes P Q H)
    (hheld : HeldRoot Δ d.root) :
    ∀ d' H', HClo P Δ d' H' → HServes P Q H' → d' = d := by
  generalize hF : [HF.plain Q] = Fs at h
  generalize hD : [d] = ds at h
  induction h with
  | nil => cases hF
  | cons h₁ h₂ ih₁ _ =>
    cases hF; cases hD; cases h₂
    apply ih₁ <;> first | rfl | assumption
  | given _ _ halone =>
    cases hF; cases hD
    exact (halone hheld).1
  | qgiven hna => cases hF; cases hD; exact (hna ⟨_, _, hc, hs⟩).elim
  | prim => cases hD; cases hc
  | strct hna => cases hF; cases hD; exact (hna ⟨_, _, hc, hs⟩).elim
  | inst hna => cases hF; cases hD; exact (hna ⟨_, _, hc, hs⟩).elim
  | lam => cases hF
  | qdirect => cases hF

end Flick.Elab
