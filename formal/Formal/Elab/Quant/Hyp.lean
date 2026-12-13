import Formal.Elab.Quant.Alpha

/-!
# Coherence hypotheses for quantified superclass entailment (`QCoherent`)

Defines:
- `QCloBound`, `QCloQBound`, `QEntBound`: slot-obligation bounded derivations parameterized
  by a predicate `Ok : Cn × Cn → Prop` on `(carrier, target)` slot projections performed
  under outer substitution `θ`.
- `QCoherent P lt slotLt clsLt instLt`: explicit coherence hypotheses covering:
  - **K1'** (`k1'`): instance uniqueness under variance-directed `QServes`;
  - **Variance direction** (`super_serves`, `qsuper_serves`): plain superclasses preserve
    `QServes`, and quantified superclasses are contravariant in premises and covariant in head;
  - **K5 entailment well-foundedness** (`lt_wf`, `lt_trans`, `k5inst`, `k5mono`, `k5super`,
    `k5fields`, `k5qprem`): Paterson termination for instances, plain superclasses, structural
    fields, and quantified superclass premises;
  - **Superclass & instance-slot acyclicity** (`clsLt_wf`, `cls_plainSuper`, `cls_quantSuper`,
    `instLt_wf`, `inst_slot_acyclic`): rules out cyclic class hierarchies and self/mutual
    instance superclass cycles (`FLICK-C008`);
  - **Slot-unfolding well-foundedness & K7** (`slotLt_wf`, `slot_fields`, `k7_plain`,
    `k7_quant`): every plain and quantified instance slot body is validly entailed and
    strictly descends in `slotLt` at every slot projection it performs;
  - **K6 compiler classes** (`k6prim`, `k6struct`, `primStruct`, `primSupers`, `primVar`,
    `structSupers`, `structNoQuant`, `fields_serves`, `fields_sub`, `fields_subst`,
    `prims_subst`).
- `QExprs`, `QSim`: expression skeletons and simulation hypothesis for `T6b_quant`.
- `Coherent.toQCoherent`: conservative embedding proving every plain `Coherent P lt`
  satisfies `QCoherent P.toQProg`.
-/

namespace Flick.Elab

/-! ### Slot-obligation bounded derivations -/

/-- Atomic closure `QClo` tracking every `(carrier, target)` plain slot projection under `θ`. -/
inductive QCloBound (P : QProg) (Ok : Cn × Cn → Prop) (Δ : List Cn) (θ : Nat → Ty) :
    QDict → Cn → Prop
  | given {k Q} : Δ[k]? = some Q → QCloBound P Ok Δ θ (.var k) Q
  | super {d Q i S} :
      QCloBound P Ok Δ θ d Q →
      P.plainSuper Q i = some S →
      Ok (Q.subst θ, S.subst θ) →
      QCloBound P Ok Δ θ (.slot d i) S

/-- Quantified closure `QCloQ` at instantiation `ts` tracking every `(carrier, target)` plain
and quantified slot projection performed under `θ`. -/
inductive QCloQBound (P : QProg) (Ok : Cn × Cn → Prop) (Δ : List Cn) (θ : Nat → Ty) :
    QPath → QSpec → (Nat → Ty) → Prop
  | ofPlain {d Q i qs ts} :
      QCloBound P Ok Δ θ d Q →
      P.quantSuper Q i = some qs →
      Ok (Q.subst θ, (qs.instHead ts).subst θ) →
      QCloQBound P Ok Δ θ (.base d i qs.premises.length) qs ts
  | plainSuper {p qs i S ts} :
      QCloQBound P Ok Δ θ p qs ts →
      P.plainSuper qs.head i = some S →
      Ok ((qs.instHead ts).subst θ, (S.subst (instQ qs.k ts)).subst θ) →
      QCloQBound P Ok Δ θ (.super p i) ⟨qs.k, qs.premises, S⟩ ts
  | quantSuper {p qs₁ i qs₂ ts} :
      QCloQBound P Ok Δ θ p qs₁ (composeOuterTs qs₂.k ts) →
      P.quantSuper qs₁.head i = some qs₂ →
      Ok ((qs₁.instHead (composeOuterTs qs₂.k ts)).subst θ,
          (qs₂.head.subst (instQ (qs₂.k + qs₁.k) ts)).subst θ) →
      QCloQBound P Ok Δ θ (.quant p i qs₁.premises.length qs₂.premises.length)
        (qs₁.compose qs₂) ts

/-- Quantified entailment `QEnt` tracking every `(carrier, target)` slot projection under `θ`. -/
inductive QEntBound (P : QProg) (Ok : Cn × Cn → Prop) (Δ : List Cn) (θ : Nat → Ty) :
    List Cn → List QDict → Prop
  | nil : QEntBound P Ok Δ θ [] []
  | cons {Q d qs ds} :
      QEntBound P Ok Δ θ [Q] [d] →
      QEntBound P Ok Δ θ qs ds →
      QEntBound P Ok Δ θ (Q :: qs) (d :: ds)
  | given {Q H d} :
      QCloBound P Ok Δ θ d H → QServes P Q H → QEntBound P Ok Δ θ [Q] [d]
  | qgiven {Q p qs ts es} :
      QCloQBound P Ok Δ θ p qs ts →
      QServes P Q (qs.instHead ts) →
      QEntBound P Ok Δ θ (qs.instPremises ts) es →
      QEntBound P Ok Δ θ [Q] [p.eval es]
  | prim {Q p} :
      P.primC Q.cls = true → P.prims Q = some p → QEntBound P Ok Δ θ [Q] [.prim p Q]
  | strct {C τ ts ds} :
      P.structC C = true → P.fields τ = some ts →
      QEntBound P Ok Δ θ (ts.map fun t => ⟨C, [t]⟩) ds →
      QEntBound P Ok Δ θ [⟨C, [τ]⟩] [qapps (.strct C τ) ds]
  | inst {Q I ins σ ds} :
      P.insts I = some ins →
      QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
      QEntBound P Ok Δ θ (ins.ctx.map (·.subst σ)) ds →
      QEntBound P Ok Δ θ [Q] [qapps (.inst I) ds]

theorem QCloBound.mono {P : QProg} {Ok₁ Ok₂ : Cn × Cn → Prop}
    (hm : ∀ p, Ok₁ p → Ok₂ p) {Δ θ d Q} (h : QCloBound P Ok₁ Δ θ d Q) :
    QCloBound P Ok₂ Δ θ d Q := by
  induction h with
  | given hk => exact .given hk
  | super _ hs hok ih => exact .super ih hs (hm _ hok)

theorem QCloQBound.mono {P : QProg} {Ok₁ Ok₂ : Cn × Cn → Prop}
    (hm : ∀ p, Ok₁ p → Ok₂ p) {Δ θ p qs ts} (h : QCloQBound P Ok₁ Δ θ p qs ts) :
    QCloQBound P Ok₂ Δ θ p qs ts := by
  induction h with
  | ofPlain hc hq hok => exact .ofPlain (hc.mono hm) hq (hm _ hok)
  | plainSuper _ hs hok ih => exact .plainSuper ih hs (hm _ hok)
  | quantSuper _ hq hok ih => exact .quantSuper ih hq (hm _ hok)

theorem QEntBound.mono {P : QProg} {Ok₁ Ok₂ : Cn × Cn → Prop}
    (hm : ∀ p, Ok₁ p → Ok₂ p) {Δ θ qs ds} (h : QEntBound P Ok₁ Δ θ qs ds) :
    QEntBound P Ok₂ Δ θ qs ds := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc hserv => exact .given (hc.mono hm) hserv
  | qgiven hcq hserv _ ih => exact .qgiven (hcq.mono hm) hserv ih
  | prim h1 h2 => exact .prim h1 h2
  | strct h1 h2 _ ih => exact .strct h1 h2 ih
  | inst h1 h2 _ ih => exact .inst h1 h2 ih

theorem QClo.toBound {P : QProg} {Ok : Cn × Cn → Prop} (hok : ∀ p, Ok p)
    {Δ d Q} (θ : Nat → Ty) (h : QClo P Δ d Q) : QCloBound P Ok Δ θ d Q := by
  induction h with
  | given hk => exact .given hk
  | super _ hs ih => exact .super ih hs (hok _)

theorem QCloQ.toBound {P : QProg} {Ok : Cn × Cn → Prop} (hok : ∀ p, Ok p)
    {Δ p qs} (ts θ : Nat → Ty) (h : QCloQ P Δ p qs) : QCloQBound P Ok Δ θ p qs ts := by
  induction h generalizing ts with
  | ofPlain hc hq => exact .ofPlain (hc.toBound hok θ) hq (hok _)
  | plainSuper _ hs ih => exact .plainSuper (ih ts) hs (hok _)
  | quantSuper _ hq ih => exact .quantSuper (ih (composeOuterTs _ ts)) hq (hok _)

theorem QEnt.toBound {P : QProg} {Ok : Cn × Cn → Prop} (hok : ∀ p, Ok p)
    {Δ qs ds} (θ : Nat → Ty) (h : QEnt P Δ qs ds) : QEntBound P Ok Δ θ qs ds := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc hserv => exact .given (hc.toBound hok θ) hserv
  | qgiven hcq hserv _ ih => exact .qgiven (hcq.toBound hok _ θ) hserv ih
  | prim h1 h2 => exact .prim h1 h2
  | strct h1 h2 _ ih => exact .strct h1 h2 ih
  | inst h1 h2 _ ih => exact .inst h1 h2 ih

theorem QCloBound.toQClo {P : QProg} {Ok : Cn × Cn → Prop} {Δ θ d Q}
    (h : QCloBound P Ok Δ θ d Q) : QClo P Δ d Q := by
  induction h with
  | given hk => exact .given hk
  | super _ hs _ ih => exact .super ih hs

theorem QCloQBound.toQCloQ {P : QProg} {Ok : Cn × Cn → Prop} {Δ θ p qs ts}
    (h : QCloQBound P Ok Δ θ p qs ts) : QCloQ P Δ p qs := by
  induction h with
  | ofPlain hc hq _ => exact .ofPlain hc.toQClo hq
  | plainSuper _ hs _ ih => exact .plainSuper ih hs
  | quantSuper _ hq _ ih => exact .quantSuper ih hq

theorem QEntBound.toQEnt {P : QProg} {Ok : Cn × Cn → Prop} {Δ θ qs ds}
    (h : QEntBound P Ok Δ θ qs ds) : QEnt P Δ qs ds := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc hserv => exact .given hc.toQClo hserv
  | qgiven hcq hserv _ ih => exact .qgiven hcq.toQCloQ hserv ih
  | prim h1 h2 => exact .prim h1 h2
  | strct h1 h2 _ ih => exact .strct h1 h2 ih
  | inst h1 h2 _ ih => exact .inst h1 h2 ih

/-! ### Explicit coherence premises `QCoherent` -/

/-- Coherence premises for quantified superclass entailment:
- `lt`: well-founded transitive constraint order (K5);
- `slotLt`: well-founded order on `(carrier, target)` slot projections;
- `clsLt`: well-founded class-hierarchy order (superclass acyclicity, `FLICK-C008`);
- `instLt`: well-founded instance-slot dependency order (`record.rs`, `FLICK-C008`). -/
structure QCoherent (P : QProg) (lt : Cn → Cn → Prop) (slotLt : Cn × Cn → Cn × Cn → Prop)
    (clsLt : Nat → Nat → Prop) (instLt : Nat → Nat → Prop) : Prop where
  /-- K1': instance uniqueness under variance-directed `QServes`. -/
  k1' : ∀ {I J ins jns σ σ' Q}, P.insts I = some ins → P.insts J = some jns →
    QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
    QServes P Q ⟨jns.cls, jns.head.map (·.subst σ')⟩ → I = J
  /-- Plain superclass projection respects `QServes`. -/
  super_serves : ∀ {Q H i SQ SH}, QServes P Q H →
    P.plainSuper Q i = some SQ → P.plainSuper H i = some SH → QServes P SQ SH
  /-- Quantified superclass projection respects `QServes`:
  contravariant in premises (`P_H` served by `P_Q`) and covariant in head (`H_Q` served by `H_H`),
  matching arrow subtyping on `∀ᾱ. D_{P̄} →P D_H`. -/
  qsuper_serves : ∀ {Q H i qsQ qsH ts}, QServes P Q H →
    P.quantSuper Q i = some qsQ → P.quantSuper H i = some qsH →
    qsQ.k = qsH.k ∧
    qsQ.premises.length = qsH.premises.length ∧
    All2 (fun pQ pH => QServes P pH pQ) (qsQ.instPremises ts) (qsH.instPremises ts) ∧
    QServes P (qsQ.instHead ts) (qsH.instHead ts)
  /-- K5: well-founded transitive order on constraints. -/
  lt_wf : WellFounded lt
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- K5 (instances): every context constraint of an instance serving `Q` is below `Q`. -/
  k5inst : ∀ {I ins c σ Q}, P.insts I = some ins → c ∈ ins.ctx →
    QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ → lt (c.subst σ) Q
  /-- K5 (monotone contexts): two instantiations of one instance serving a common query `Q`
  have context constraints serving common queries strictly below `Q`. -/
  k5mono : ∀ {I ins σ₁ σ₂ Q}, P.insts I = some ins →
    QServes P Q ⟨ins.cls, ins.head.map (·.subst σ₁)⟩ →
    QServes P Q ⟨ins.cls, ins.head.map (·.subst σ₂)⟩ →
    ∀ c ∈ ins.ctx, ∃ q, lt q Q ∧ QServes P q (c.subst σ₁) ∧ QServes P q (c.subst σ₂)
  /-- K5 (plain superclasses): every plain superclass is strictly below its class. -/
  k5super : ∀ {Q i S}, P.plainSuper Q i = some S → lt S Q
  /-- K5 (structural fields): every field constraint is strictly below its record constraint. -/
  k5fields : ∀ {C τ ts t}, P.structC C = true → P.fields τ = some ts → t ∈ ts →
    lt ⟨C, [t]⟩ ⟨C, [τ]⟩
  /-- K5 (quantified superclass Paterson termination): every instantiated quantified premise
  is strictly below its instantiated head (`declare_quantified.rs`, `FLICK-C007`). -/
  k5qprem : ∀ {Q i qs ts p}, P.quantSuper Q i = some qs → p ∈ qs.instPremises ts →
    lt p (qs.instHead ts)
  /-- Class superclass acyclicity (`declare.rs`, `FLICK-C008`). -/
  clsLt_wf : WellFounded clsLt
  cls_plainSuper : ∀ {C i : Nat} {S : Cn}, (P.supers C)[i]? = some (SuperDecl.plain S) → clsLt S.cls C
  cls_quantSuper : ∀ {C i : Nat} {qs : QSpec}, (P.supers C)[i]? = some (SuperDecl.quant qs) → clsLt qs.head.cls C
  /-- Instance superclass slot acyclicity (`record.rs`, `FLICK-C008`):
  an instance's superclass slot bodies may reference only strictly lower instances. -/
  instLt_wf : WellFounded instLt
  inst_slot_acyclic : ∀ {I : Nat} {ins : QInst} {i : Nat} {s : QDict} {J : Nat},
    P.insts I = some ins → ins.slots[i]? = some s → s.UsesInst J → instLt J I
  /-- Slot-unfolding well-foundedness for plain and quantified superclass projections. -/
  slotLt_wf : WellFounded slotLt
  slot_fields : ∀ {C : Nat} {τ : Ty} {ts : List Ty} {t : Ty} {i : Nat} {S : Cn},
    P.structC C = true → P.fields τ = some ts → t ∈ ts →
    (P.supers C)[i]? = some (SuperDecl.plain S) →
    slotLt (⟨C, [t]⟩, ⟨S.cls, [t]⟩) (⟨C, [τ]⟩, ⟨S.cls, [τ]⟩)
  /-- K6: compiler-owned primitive and structural classes. -/
  k6prim : ∀ {C I : Nat} {ins : QInst}, P.primC C = true → P.insts I = some ins → ins.cls ≠ C
  k6struct : ∀ {C : Nat} {τ : Ty} {ts : List Ty} {I : Nat} {ins : QInst} {σ : Nat → Ty} {Q : Cn},
    P.structC C = true → P.fields τ = some ts →
    P.insts I = some ins → QServes P Q ⟨C, [τ]⟩ →
    QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ → False
  primStruct : ∀ {C : Nat}, P.primC C = true → P.structC C = false
  primSupers : ∀ {C : Nat}, P.primC C = true → P.supers C = []
  primVar : ∀ {C : Nat}, P.primC C = true → ∀ j, P.clsVar C j = .inv
  structSupers : ∀ {C i : Nat} {S : Cn}, P.structC C = true →
    (P.supers C)[i]? = some (SuperDecl.plain S) → P.structC S.cls = true ∧ S.args = [Ty.var 0]
  structNoQuant : ∀ {C i : Nat} {qs : QSpec}, P.structC C = true →
    (P.supers C)[i]? = some (SuperDecl.quant qs) → False
  fields_serves : ∀ {C τ τ₁ τ₂ ts₁ ts₂}, P.structC C = true →
    P.fields τ₁ = some ts₁ → P.fields τ₂ = some ts₂ →
    QServes P ⟨C, [τ]⟩ ⟨C, [τ₁]⟩ → QServes P ⟨C, [τ]⟩ ⟨C, [τ₂]⟩ →
    ts₁.length = ts₂.length ∧
    ∀ (j : Nat) (t₁ t₂ : Ty), ts₁[j]? = some t₁ → ts₂[j]? = some t₂ →
      ∃ q, lt q ⟨C, [τ]⟩ ∧ QServes P q ⟨C, [t₁]⟩ ∧ QServes P q ⟨C, [t₂]⟩
  fields_sub : ∀ {C τ_Q τ_H ts_H}, P.structC C = true → P.fields τ_H = some ts_H →
    QServes P ⟨C, [τ_Q]⟩ ⟨C, [τ_H]⟩ →
    ∃ ts_Q, P.fields τ_Q = some ts_Q ∧ ts_Q.length = ts_H.length ∧
      ∀ (j : Nat) (t_Q t_H : Ty), ts_Q[j]? = some t_Q → ts_H[j]? = some t_H →
        QServes P ⟨C, [t_Q]⟩ ⟨C, [t_H]⟩
  /-- K7 (plain slots): each plain superclass slot of an instance is entailed from `ins.ctx`
  and its slot projections strictly descend in `slotLt`. -/
  k7_plain : ∀ {I ins i S_ins}, P.insts I = some ins →
    P.plainSuper ⟨ins.cls, ins.head⟩ i = some S_ins →
    ∃ s, ins.slots[i]? = some s ∧
      ∀ {σ Q S}, QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
        P.plainSuper Q i = some S →
        QEntBound P (fun p => slotLt p (Q, S)) ins.ctx σ [S_ins] [s]
  /-- K7 (quantified slots): each quantified superclass slot `∀ᾱ. P̄ ⇒ H` of an instance holds
  `QDict.lam |P̄| s` where `s` is entailed from `P̄ ++ ins.ctx↑` under `|ᾱ|` rigid binders and
  every slot projection performed by `s` strictly descends in `slotLt`. -/
  k7_quant : ∀ {I ins i qs_ins}, P.insts I = some ins →
    P.quantSuper ⟨ins.cls, ins.head⟩ i = some qs_ins →
    ∃ s, ins.slots[i]? = some (.lam qs_ins.premises.length s) ∧
      ∀ {σ Q qs ts}, QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ →
        P.quantSuper Q i = some qs →
        QEntBound P (fun p => slotLt p (Q, qs.instHead ts))
          (qs_ins.premises ++ ins.ctx.map (Cn.ren (· + qs_ins.k)))
          (quantSubst qs_ins.k ts σ) [qs_ins.head] [s]
  /-- (Struct) and (Prim) commute with type substitution. -/
  fields_subst : ∀ {τ ts θ}, P.fields τ = some ts → P.fields (τ.subst θ) = some (ts.map (·.subst θ))
  prims_subst : ∀ {Q p θ}, P.prims Q = some p → P.prims (Q.subst θ) = some p

/-- Expression skeletons with quantified dictionary holes for `T6b_quant`. -/
structure QExprs where
  Skel : Type
  Out : Type
  Ok : Skel → List QDict → Prop
  run : Skel → List QDict → Out

/-- Simulation hypothesis for `T6b_quant`: filling holes with `QEqv`-equivalent dictionaries
preserves the observed result. -/
def QSim (P : QProg) (X : QExprs) : Prop :=
  ∀ s ds ds', All2 (QEqv P) ds ds' → X.Ok s ds → X.Ok s ds' → X.run s ds = X.run s ds'


end Flick.Elab
