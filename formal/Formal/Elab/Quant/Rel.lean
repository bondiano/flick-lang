import Formal.Elab.Quant.Syntax

/-!
# Quantified superclass closure, entailment, normalization, equivalence, and strict policy
-/

namespace Flick.Elab

/-- Atomic superclass closure `Δ*`: assumptions in `Δ` and their transitive plain superclasses. -/
inductive QClo (P : QProg) (Δ : List Cn) : QDict → Cn → Prop
  | given {k Q} : Δ[k]? = some Q → QClo P Δ (.var k) Q
  | super {d Q i S} : QClo P Δ d Q → P.plainSuper Q i = some S → QClo P Δ (.slot d i) S

/-- Quantified superclass closure `Δ*_∀`:
- `ofPlain`: plain-to-quantified superclass slot projection from `QClo`;
- `plainSuper`: quantified-to-plain superclass projection on the head;
- `quantSuper`: quantified-to-quantified superclass projection with capture-avoiding binder
  composition. -/
inductive QCloQ (P : QProg) (Δ : List Cn) : QPath → QSpec → Prop
  | ofPlain {d Q i qs} :
      QClo P Δ d Q →
      P.quantSuper Q i = some qs →
      QCloQ P Δ (.base d i qs.premises.length) qs
  | plainSuper {p qs i S} :
      QCloQ P Δ p qs →
      P.plainSuper qs.head i = some S →
      QCloQ P Δ (.super p i) ⟨qs.k, qs.premises, S⟩
  | quantSuper {p qs₁ i qs₂} :
      QCloQ P Δ p qs₁ →
      P.quantSuper qs₁.head i = some qs₂ →
      QCloQ P Δ (.quant p i qs₁.premises.length qs₂.premises.length) (qs₁.compose qs₂)

/-- Declarative quantified entailment `Δ ⊩_∀ Q̄ ⇝ d̄`, extending `Ent` with variance-directed
atomic givens and quantified superclass elimination (`qgiven`). -/
inductive QEnt (P : QProg) (Δ : List Cn) : List Cn → List QDict → Prop
  | nil : QEnt P Δ [] []
  | cons {Q d qs ds} : QEnt P Δ [Q] [d] → QEnt P Δ qs ds → QEnt P Δ (Q :: qs) (d :: ds)
  | given {Q H d} : QClo P Δ d H → QServes P Q H → QEnt P Δ [Q] [d]
  | qgiven {Q p qs ts es} :
      QCloQ P Δ p qs →
      QServes P Q (qs.instHead ts) →
      QEnt P Δ (qs.instPremises ts) es →
      QEnt P Δ [Q] [p.eval es]
  | prim {Q p} : P.primC Q.cls = true → P.prims Q = some p → QEnt P Δ [Q] [.prim p Q]
  | strct {C τ ts ds} : P.structC C = true → P.fields τ = some ts →
      QEnt P Δ (ts.map fun t => ⟨C, [t]⟩) ds → QEnt P Δ [⟨C, [τ]⟩] [qapps (.strct C τ) ds]
  | inst {Q I ins σ ds} : P.insts I = some ins →
      QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
      QEnt P Δ (ins.ctx.map (·.subst σ)) ds →
      QEnt P Δ [Q] [qapps (.inst I) ds]

/-- Closing substitution `(θ, ρ)` supplying closed derivations for every assumption in `Δ`. -/
def QCloses (P : QProg) (Δ : List Cn) (θ : Nat → Ty) (ρ : Nat → QDict) : Prop :=
  ∀ k Q, Δ[k]? = some Q → QEnt P [] [Q.subst θ] [ρ k]

/-- A dictionary term contains no `QDict.lam` abstraction. Every dictionary constructed by
`QEnt` (and every quantified slot body under its outer `QDict.lam`) satisfies `QDict.Plain`. -/
def QDict.Plain : QDict → Prop
  | .var _ | .inst _ | .strct _ _ | .prim _ _ => True
  | .slot d _ => d.Plain
  | .ap d e => d.Plain ∧ e.Plain
  | .lam _ _ => False

/-- A `QPath` is plain when its base dictionary contains no `QDict.lam`. -/
def QPath.Plain : QPath → Prop
  | .base d _ _ => d.Plain
  | .super p _ => p.Plain
  | .quant p _ _ _ => p.Plain

/-- Semantic dictionary equivalence `≈_∀`: least congruence (under `slot` and `ap`) with
closed dictionary β-reduction (`beta`), plain instance slot unfolding (`instSlot`),
quantified instance slot unfolding + β-reduction (`quantInstSlot`), structural slot unfolding
(`strctSlot`), and type-erasure rules (`strctSub`, `strctLe`, `primSub`).
Because `beta`, `instSlot`, and `quantInstSlot` operate on plain bodies over closed derivations,
every `QEqv` pair preserves operational evaluation values (`CoreSem.qeqv_sem`) in λFlick⁺. -/
inductive QEqv (P : QProg) : QDict → QDict → Prop
  | refl {d} : QEqv P d d
  | symm {d e} : QEqv P d e → QEqv P e d
  | trans {d e f} : QEqv P d e → QEqv P e f → QEqv P d f
  | slot {d e i} : QEqv P d e → QEqv P (.slot d i) (.slot e i)
  | ap {d d' e e'} : QEqv P d d' → QEqv P e e' → QEqv P (.ap d e) (.ap d' e')
  | beta {n b qs es} :
      b.Plain →
      es.length = n →
      QEnt P [] qs es →
      QEqv P (qapps (.lam n b) es) (b.subst (dinst es))
  | instSlot {I ins i s σ ds} :
      P.insts I = some ins → ins.slots[i]? = some s → s.Plain →
      QEnt P [] (ins.ctx.map (·.subst σ)) ds →
      QEqv P (.slot (qapps (.inst I) ds) i) (s.subst (argsQ ds))
  | quantInstSlot {I ins i n s σ ds pqs es} :
      P.insts I = some ins → ins.slots[i]? = some (.lam n s) → s.Plain →
      QEnt P [] (ins.ctx.map (·.subst σ)) ds →
      es.length = n →
      QEnt P [] pqs es →
      QEqv P (qapps (.slot (qapps (.inst I) ds) i) es) (s.subst (appendD es (argsQ ds)))
  | strctSlot {C τ ts i S ds} :
      P.structC C = true → (P.supers C)[i]? = some (.plain S) →
      P.fields τ = some ts → QEnt P [] (ts.map fun t => ⟨C, [t]⟩) ds →
      QEqv P (.slot (qapps (.strct C τ) ds) i) (qapps (.strct S.cls τ) (ds.map (.slot · i)))
  | strctSub {C τ ts θ} :
      P.structC C = true → P.fields τ = some ts →
      QEqv P (.strct C τ) (.strct C (τ.subst θ))
  | strctLe {C τ₁ τ₂ ts₁ ts₂} :
      P.structC C = true → P.fields τ₁ = some ts₁ → P.fields τ₂ = some ts₂ →
      (∃ τ, QServes P ⟨C, [τ]⟩ ⟨C, [τ₁]⟩ ∧ QServes P ⟨C, [τ]⟩ ⟨C, [τ₂]⟩) →
      QEqv P (.strct C τ₁) (.strct C τ₂)
  | primSub {p q θ} :
      P.primC q.cls = true → P.prims q = some p →
      QEqv P (.prim p q) (.prim p (q.subst θ))

/-- Single-step directed dictionary normalization (β-reduction + plain/quantified slot unfolding
on closed arguments). Explicitly distinguished from semantic dictionary equivalence `QEqv`. -/
inductive QRed (P : QProg) : QDict → QDict → Prop
  | beta {n b qs es} :
      b.Plain →
      es.length = n →
      QEnt P [] qs es →
      QRed P (qapps (.lam n b) es) (b.subst (dinst es))
  | instSlot {I ins i s σ ds} :
      P.insts I = some ins → ins.slots[i]? = some s → s.Plain →
      QEnt P [] (ins.ctx.map (·.subst σ)) ds →
      QRed P (.slot (qapps (.inst I) ds) i) (s.subst (argsQ ds))
  | quantInstSlot {I ins i n s σ ds pqs es} :
      P.insts I = some ins → ins.slots[i]? = some (.lam n s) → s.Plain →
      QEnt P [] (ins.ctx.map (·.subst σ)) ds →
      es.length = n →
      QEnt P [] pqs es →
      QRed P (qapps (.slot (qapps (.inst I) ds) i) es) (s.subst (appendD es (argsQ ds)))
  | strctSlot {C τ ts i S ds} :
      P.structC C = true → (P.supers C)[i]? = some (.plain S) →
      P.fields τ = some ts → QEnt P [] (ts.map fun t => ⟨C, [t]⟩) ds →
      QRed P (.slot (qapps (.strct C τ) ds) i) (qapps (.strct S.cls τ) (ds.map (.slot · i)))
  | slot {d d' i} : QRed P d d' → QRed P (.slot d i) (.slot d' i)
  | apL {d d' e} : QRed P d d' → QRed P (.ap d e) (.ap d' e)
  | apR {d e e'} : QRed P e e' → QRed P (.ap d e) (.ap d e')

/-- Reflexive-transitive closure of directed dictionary normalization `QRed`. -/
inductive QRedStar (P : QProg) : QDict → QDict → Prop
  | refl {d} : QRedStar P d d
  | step {d e f} : QRed P d e → QRedStar P e f → QRedStar P d f

/-- A dictionary is in `QRed`-normal form when no directed reduction step applies. -/
def QNormal (P : QProg) (d : QDict) : Prop :=
  ∀ d', ¬ QRed P d d'

/-- Binder-permutation α-equivalence on de Bruijn `QSpec`s: two quantified specifications
of equal binder arity `k` are α-equivalent iff a bijection `π` on `{0 … k-1}` (fixing `≥ k`)
maps `qs₁`'s premises and head to `qs₂`'s. Matches `canonical_quant` in `flick-core` and
`flick-model`. -/
def QSpec.AlphaEquiv (qs₁ qs₂ : QSpec) : Prop :=
  qs₁.k = qs₂.k ∧
  ∃ (π π_inv : Nat → Nat),
    (∀ n, n < qs₁.k → π n < qs₁.k) ∧
    (∀ n, n < qs₁.k → π_inv n < qs₁.k) ∧
    (∀ n, qs₁.k ≤ n → π n = n) ∧
    (∀ n, qs₁.k ≤ n → π_inv n = n) ∧
    (∀ n, π_inv (π n) = n) ∧
    (∀ n, π (π_inv n) = n) ∧
    qs₁.premises.map (Cn.ren π) = qs₂.premises ∧
    qs₁.head.ren π = qs₂.head

/-- A quantified given in `QCloQ P Δ` matches query `Q` via instantiation `ts`. -/
def QuantMatch (P : QProg) (Δ : List Cn) (Q : Cn) (p : QPath) (qs : QSpec) (ts : Nat → Ty) : Prop :=
  QCloQ P Δ p qs ∧ QServes P Q (qs.instHead ts)

/-- A global instance `I` matches query `Q` via substitution `σ`. -/
def InstMatch (P : QProg) (Q : Cn) (I : Nat) (ins : QInst) (σ : Nat → Ty) : Prop :=
  P.insts I = some ins ∧ QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩

/-- A built-in structural record/tuple instance matches query `Q`. -/
def StructMatch (P : QProg) (Q : Cn) : Prop :=
  ∃ C τ ts, Q = ⟨C, [τ]⟩ ∧ P.structC C = true ∧ P.fields τ = some ts

/-- **Strict overlap-rejection policy** (no arbitrary deterministic tie-breaker):
for a query `Q` resolved via non-atomic/non-primitive candidates in `Δ`:
1. any two matching quantified givens must be α-equivalent (`QSpec.AlphaEquiv`),
2. no matching quantified given may overlap a matching global instance, and
3. no matching quantified given may overlap a matching structural instance. -/
def StrictQuantOk (P : QProg) (Δ : List Cn) (Q : Cn) : Prop :=
  (∀ p₁ qs₁ ts₁ p₂ qs₂ ts₂,
    QuantMatch P Δ Q p₁ qs₁ ts₁ → QuantMatch P Δ Q p₂ qs₂ ts₂ → qs₁.AlphaEquiv qs₂) ∧
  (∀ p qs ts I ins σ,
    QuantMatch P Δ Q p qs ts → InstMatch P Q I ins σ → False) ∧
  (∀ p qs ts,
    QuantMatch P Δ Q p qs ts → StructMatch P Q → False)

/-- Quantified entailment governed by the strict overlap-rejection policy (`StrictQuantOk`).
Atomic givens and primitives follow documented precedence; every quantified, structural,
or global-instance resolution step enforces `StrictQuantOk`. -/
inductive StrictQEnt (P : QProg) (Δ : List Cn) : List Cn → List QDict → Prop
  | nil : StrictQEnt P Δ [] []
  | cons {Q d qs ds} :
      StrictQEnt P Δ [Q] [d] → StrictQEnt P Δ qs ds → StrictQEnt P Δ (Q :: qs) (d :: ds)
  | given {Q H d} :
      QClo P Δ d H → QServes P Q H → StrictQEnt P Δ [Q] [d]
  | prim {Q p} :
      P.primC Q.cls = true → P.prims Q = some p → StrictQEnt P Δ [Q] [.prim p Q]
  | qgiven {Q p qs ts es} :
      (∀ d H, QClo P Δ d H → ¬ QServes P Q H) →
      P.primC Q.cls = false →
      StrictQuantOk P Δ Q →
      QCloQ P Δ p qs →
      QServes P Q (qs.instHead ts) →
      StrictQEnt P Δ (qs.instPremises ts) es →
      StrictQEnt P Δ [Q] [p.eval es]
  | strct {C τ ts ds} :
      (∀ d H, QClo P Δ d H → ¬ QServes P ⟨C, [τ]⟩ H) →
      P.primC C = false →
      StrictQuantOk P Δ ⟨C, [τ]⟩ →
      P.structC C = true → P.fields τ = some ts →
      StrictQEnt P Δ (ts.map fun t => ⟨C, [t]⟩) ds →
      StrictQEnt P Δ [⟨C, [τ]⟩] [qapps (.strct C τ) ds]
  | inst {Q I ins σ ds} :
      (∀ d H, QClo P Δ d H → ¬ QServes P Q H) →
      P.primC Q.cls = false →
      StrictQuantOk P Δ Q →
      P.insts I = some ins →
      QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
      StrictQEnt P Δ (ins.ctx.map (·.subst σ)) ds →
      StrictQEnt P Δ [Q] [qapps (.inst I) ds]

end Flick.Elab
