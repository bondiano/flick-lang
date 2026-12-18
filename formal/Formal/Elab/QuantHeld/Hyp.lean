import Formal.Elab.QuantHeld.Inv

/-!
# Held quantified constraints: what the checker guarantees

`HCoherent` lists the program properties the coherence proof of `Formal.Elab.QuantHeld.Bisim`
rests on, each a check of the class declarations and instances:

- `k1'`: instance uniqueness, as `QCoherent.k1'` (overlap checks, `FLICK-C003`).
- `ctx_coserve`: two instantiations of one instance serving a common query give each context
  entry a common query (plain) or heads with a common query at every instantiation
  (quantified); `QCoherent.k5mono` without its order, for quantified entries too.
- `super_serves`, `qsuper_serves`: superclass projection respects serving, as in `QCoherent`.
- `k6prim`, `k6struct`, `primStruct`, `primVar`, `structSupers`, `fields_serves`,
  `fields_subst`, `prims_subst`: compiler-owned classes, as in `QCoherent`.
- `plain_slot`, `quant_slot`: every superclass slot of an instance is derived from its context,
  a quantified one as a dictionary lambda over its premises (`QCoherent.k7_plain`, `k7_quant`
  without the descent bound).

No well-founded order is assumed: relatedness is coinductive.
-/

namespace Flick.Elab

/-- Forms of one context entry at two instantiations: plain constraints with a common query, or
quantified constraints whose heads have one at every instantiation. -/
def CoServed (P : HProg) : HF → HF → Prop
  | .plain c₁, .plain c₂ => ∃ q, HServes P q c₁ ∧ HServes P q c₂
  | .quant qs₁, .quant qs₂ =>
    ∀ ts, ∃ q, HServes P q (qs₁.instHead ts) ∧ HServes P q (qs₂.instHead ts)
  | _, _ => False

/-- Program properties for the coherence of held and rank-2 quantified evidence. -/
structure HCoherent (P : HProg) : Prop where
  k1' : ∀ {I J ins jns σ σ' Q}, P.insts I = some ins → P.insts J = some jns →
    HServes P Q (ins.at σ) → HServes P Q (jns.at σ') → I = J
  ctx_coserve : ∀ {I ins σ₁ σ₂ Q}, P.insts I = some ins → HServes P Q (ins.at σ₁) →
    HServes P Q (ins.at σ₂) → ∀ F ∈ ins.ctx, CoServed P (F.subst σ₁) (F.subst σ₂)
  super_serves : ∀ {Q H i SQ SH}, HServes P Q H →
    P.base.plainSuper Q i = some SQ → P.base.plainSuper H i = some SH → HServes P SQ SH
  qsuper_serves : ∀ {Q H i qsQ qsH ts}, HServes P Q H →
    P.base.quantSuper Q i = some qsQ → P.base.quantSuper H i = some qsH →
    All2 (fun pQ pH => HServes P pH pQ) (qsQ.instPremises ts) (qsH.instPremises ts) ∧
    HServes P (qsQ.instHead ts) (qsH.instHead ts)
  k6prim : ∀ {C I : Nat} {ins : HInst}, P.base.primC C = true → P.insts I = some ins →
    ins.cls ≠ C
  k6struct : ∀ {C : Nat} {τ : Ty} {ts : List Ty} {I : Nat} {ins : HInst} {σ : Nat → Ty} {Q : Cn},
    P.base.structC C = true → P.base.fields τ = some ts → P.insts I = some ins →
    HServes P Q ⟨C, [τ]⟩ → HServes P Q (ins.at σ) → False
  primStruct : ∀ {C : Nat}, P.base.primC C = true → P.base.structC C = false
  primVar : ∀ {C : Nat}, P.base.primC C = true → ∀ j, P.base.clsVar C j = .inv
  structSupers : ∀ {C i : Nat} {S : Cn}, P.base.structC C = true →
    (P.base.supers C)[i]? = some (SuperDecl.plain S) →
    P.base.structC S.cls = true ∧ S.args = [Ty.var 0]
  fields_serves : ∀ {C τ τ₁ τ₂ ts₁ ts₂}, P.base.structC C = true →
    P.base.fields τ₁ = some ts₁ → P.base.fields τ₂ = some ts₂ →
    HServes P ⟨C, [τ]⟩ ⟨C, [τ₁]⟩ → HServes P ⟨C, [τ]⟩ ⟨C, [τ₂]⟩ →
    ts₁.length = ts₂.length ∧
    ∀ (j : Nat) (t₁ t₂ : Ty), ts₁[j]? = some t₁ → ts₂[j]? = some t₂ →
      ∃ q, HServes P q ⟨C, [t₁]⟩ ∧ HServes P q ⟨C, [t₂]⟩
  fields_subst : ∀ {τ ts θ}, P.base.fields τ = some ts →
    P.base.fields (τ.subst θ) = some (ts.map (·.subst θ))
  prims_subst : ∀ {Q p θ}, P.base.prims Q = some p → P.base.prims (Q.subst θ) = some p
  plain_slot : ∀ {I ins i S}, P.insts I = some ins →
    P.base.plainSuper ⟨ins.cls, ins.head⟩ i = some S →
    ∃ s, ins.slots[i]? = some s ∧ HEnt P ins.givens [.plain S] [s]
  quant_slot : ∀ {I ins i qs}, P.insts I = some ins →
    P.base.quantSuper ⟨ins.cls, ins.head⟩ i = some qs →
    ∃ s, ins.slots[i]? = some (.lam qs.premises.length s) ∧
      HEnt P (qs.toQ2.bodyGivens ins.givens) [.plain qs.head] [s]

end Flick.Elab
