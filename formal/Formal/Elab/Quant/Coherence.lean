import Formal.Elab.Quant.SlotOk

/-!
# Non-circularity, strict overlap rejection, diamond equivalence, and `T6b_quant`
-/

namespace Flick.Elab

variable {P : QProg} {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
  {clsLt instLt : Nat → Nat → Prop}

/-! ### Non-circularity theorems under `QCoherent` -/

/-- Transitive closure of a well-founded relation is well-founded (standalone, no Mathlib). -/
inductive TClos {α : Type} (R : α → α → Prop) : α → α → Prop
  | single {a b} : R a b → TClos R a b
  | step {a b c} : TClos R a b → R b c → TClos R a c

theorem tclos_acc {α : Type} {R : α → α → Prop} {a : α} (ha : Acc R a) : Acc (TClos R) a := by
  induction ha with
  | intro x _ ih =>
    refine Acc.intro x fun y hy => ?_
    cases hy with
    | single r => exact ih _ r
    | step hxy ryz => exact (ih _ ryz).inv hxy

theorem wf_tclos {α : Type} {R : α → α → Prop} (h : WellFounded R) : WellFounded (TClos R) :=
  ⟨fun a => tclos_acc (h.apply a)⟩

theorem wf_irrefl {α : Type} {R : α → α → Prop} (h : WellFounded R) (a : α) : ¬ R a a := by
  have hacc := h.apply a
  induction hacc with
  | intro x _ ih => exact fun hx => ih x hx hx

/-- Direct superclass edge in the class hierarchy: `C` declares `D` as either a plain
superclass or the head of a quantified superclass (`declare.rs`, `FLICK-C008`). -/
inductive SuperEdge (P : QProg) : Nat → Nat → Prop
  | plain {C i : Nat} {S : Cn} : (P.supers C)[i]? = some (SuperDecl.plain S) → SuperEdge P S.cls C
  | quant {C i : Nat} {qs : QSpec} :
      (P.supers C)[i]? = some (SuperDecl.quant qs) → SuperEdge P qs.head.cls C

theorem superEdge_wf (h : QCoherent P lt slotLt clsLt instLt) : WellFounded (SuperEdge P) :=
  ⟨fun C => by
    induction C using h.clsLt_wf.induction with
    | _ C ih =>
      refine Acc.intro C fun D hDC => ?_
      cases hDC with
      | plain hs => exact ih _ (h.cls_plainSuper hs)
      | quant hq => exact ih _ (h.cls_quantSuper hq)⟩

/-- **No cyclic superclass hierarchy**: under `QCoherent`, no class `C` can reach itself
through any non-empty chain of plain and/or quantified superclasses (`FLICK-C008`). -/
theorem no_cyclic_superclass (h : QCoherent P lt slotLt clsLt instLt) (C : Nat) :
    ¬ TClos (SuperEdge P) C C :=
  wf_irrefl (wf_tclos (superEdge_wf h)) C

/-- **No self-referential quantified superclass premise**: under `QCoherent` (`k5qprem` +
`lt_wf`), no quantified superclass `∀ᾱ. P̄ ⇒ H` can admit its own instantiated head as a
premise (`FLICK-C007`, rejecting e.g. `forall m. Monad (t m) => Monad (t m)`). -/
theorem no_self_quant_premise (h : QCoherent P lt slotLt clsLt instLt)
    {Q : Cn} {i : Nat} {qs : QSpec} {ts : Nat → Ty}
    (hq : P.quantSuper Q i = some qs) :
    qs.instHead ts ∉ qs.instPremises ts := fun hmem =>
  wf_irrefl h.lt_wf _ (h.k5qprem hq hmem)

/-- Direct instance-superclass dependency edge: instance `I` references instance `J` inside one
of its superclass slot bodies (`record.rs` `check_instance_super_cycles`). -/
def InstSlotEdge (P : QProg) (J I : Nat) : Prop :=
  ∃ (ins : QInst) (i : Nat) (s : QDict),
    P.insts I = some ins ∧ ins.slots[i]? = some s ∧ s.UsesInst J

theorem instSlotEdge_wf (h : QCoherent P lt slotLt clsLt instLt) : WellFounded (InstSlotEdge P) :=
  ⟨fun I => by
    induction I using h.instLt_wf.induction with
    | _ I ih =>
      refine Acc.intro I fun J ⟨ins, i, s, hI, hsl, huse⟩ =>
        ih J (h.inst_slot_acyclic hI hsl huse)⟩

/-- **No circular instance superclass evidence**: under `QCoherent`, no instance `I` can depend
on itself directly (`self_cycle`) or mutually (`mutual_inst`) through superclass slot bodies
(`FLICK-C008`). -/
theorem no_circular_instance_slots (h : QCoherent P lt slotLt clsLt instLt) (I : Nat) :
    ¬ TClos (InstSlotEdge P) I I :=
  wf_irrefl (wf_tclos (instSlotEdge_wf h)) I

/-! ### Strict overlap rejection theorems (no arbitrary tie-breaker) -/

/-- Every `StrictQEnt` derivation is a valid `QEnt` derivation. -/
theorem StrictQEnt.toQEnt {Δ qs : List Cn} {ds : List QDict}
    (h : StrictQEnt P Δ qs ds) : QEnt P Δ qs ds := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc hs => exact .given hc hs
  | prim h1 h2 => exact .prim h1 h2
  | qgiven _ _ _ hcq hs _ ih => exact .qgiven hcq hs ih
  | strct _ _ _ h1 h2 _ ih => exact .strct h1 h2 ih
  | inst _ _ _ h1 h2 _ ih => exact .inst h1 h2 ih

theorem StrictQEnt.single {Δ : List Cn} {Q : Cn} {d : QDict}
    (h : StrictQEnt P Δ [Q] [d]) :
    (∃ H, QClo P Δ d H ∧ QServes P Q H) ∨
    (∃ p, P.primC Q.cls = true ∧ P.prims Q = some p ∧ d = .prim p Q) ∨
    StrictQuantOk P Δ Q := by
  generalize hq : [Q] = qs at h
  generalize hd : [d] = ds at h
  induction h with
  | nil => cases hq
  | cons h₁ _ ih₁ _ => cases hq; cases hd; exact ih₁ rfl rfl
  | given hc hs => cases hq; cases hd; exact .inl ⟨_, hc, hs⟩
  | prim h1 h2 => cases hq; cases hd; exact .inr (.inl ⟨_, h1, h2, rfl⟩)
  | qgiven _ _ hok _ _ _ _ => cases hq; cases hd; exact .inr (.inr hok)
  | strct _ _ hok _ _ _ _ => cases hq; cases hd; exact .inr (.inr hok)
  | inst _ _ hok _ _ _ _ => cases hq; cases hd; exact .inr (.inr hok)

/-- **Strict rejection of distinct overlapping quantified givens**: when no atomic given or
primitive satisfies `Q`, and two non-α-equivalent quantified givens match `Q`, `StrictQEnt`
rejects `Q` for every dictionary `d` (no arbitrary tie-breaker). -/
theorem strict_rejects_distinct_quant_overlap {Δ : List Cn} {Q : Cn}
    {p₁ p₂ : QPath} {qs₁ qs₂ : QSpec} {ts₁ ts₂ : Nat → Ty}
    (hnoAtomic : ∀ d H, QClo P Δ d H → ¬ QServes P Q H)
    (hnoPrim : P.primC Q.cls = false)
    (hm₁ : QuantMatch P Δ Q p₁ qs₁ ts₁)
    (hm₂ : QuantMatch P Δ Q p₂ qs₂ ts₂)
    (hne : ¬ qs₁.AlphaEquiv qs₂) :
    ∀ d, ¬ StrictQEnt P Δ [Q] [d] := by
  intro d hd
  rcases hd.single with ⟨H, hc, hs⟩ | ⟨_, hp, _, _⟩ | hok
  · exact hnoAtomic d H hc hs
  · rw [hnoPrim] at hp; cases hp
  · exact hne (hok.1 _ _ _ _ _ _ hm₁ hm₂)

/-- **Strict rejection of quantified-vs-global overlap**: when no atomic given or primitive
satisfies `Q`, and both a quantified given and a global instance match `Q`, `StrictQEnt`
rejects `Q` for every dictionary `d`. -/
theorem strict_rejects_quant_global_overlap {Δ : List Cn} {Q : Cn}
    {p : QPath} {qs : QSpec} {ts : Nat → Ty} {I : Nat} {ins : QInst} {σ : Nat → Ty}
    (hnoAtomic : ∀ d H, QClo P Δ d H → ¬ QServes P Q H)
    (hnoPrim : P.primC Q.cls = false)
    (hmq : QuantMatch P Δ Q p qs ts)
    (hmi : InstMatch P Q I ins σ) :
    ∀ d, ¬ StrictQEnt P Δ [Q] [d] := by
  intro d hd
  rcases hd.single with ⟨H, hc, hs⟩ | ⟨_, hp, _, _⟩ | hok
  · exact hnoAtomic d H hc hs
  · rw [hnoPrim] at hp; cases hp
  · exact hok.2.1 _ _ _ _ _ _ hmq hmi

/-- **Strict rejection of quantified-vs-structural overlap**: when no atomic given or primitive
satisfies `Q`, and both a quantified given and a built-in structural instance match `Q`,
`StrictQEnt` rejects `Q` for every dictionary `d`. -/
theorem strict_rejects_quant_struct_overlap {Δ : List Cn} {Q : Cn}
    {p : QPath} {qs : QSpec} {ts : Nat → Ty}
    (hnoAtomic : ∀ d H, QClo P Δ d H → ¬ QServes P Q H)
    (hnoPrim : P.primC Q.cls = false)
    (hmq : QuantMatch P Δ Q p qs ts)
    (hms : StructMatch P Q) :
    ∀ d, ¬ StrictQEnt P Δ [Q] [d] := by
  intro d hd
  rcases hd.single with ⟨H, hc, hs⟩ | ⟨_, hp, _, _⟩ | hok
  · exact hnoAtomic d H hc hs
  · rw [hnoPrim] at hp; cases hp
  · exact hok.2.2 _ _ _ hmq hms

/-! ### Main coherence theorems (`qlemma_6_1`, `qlemma_6_2`, `qdiamond_equiv`, `T6b_quant`) -/

/-- **Quantified Lemma 6.1 (coherence of derivations under dynamic givens)**:
under `QCoherent`, any two `QEnt` derivations of `Q` from `Δ` (including plain/quantified
superclass paths and dynamic givens) yield `QEqv`-equivalent dictionaries after any valid
closing substitution `(θ, ρ)` (`QCloses P Δ θ ρ`). -/
theorem qlemma_6_1 (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn} {d₁ d₂ : QDict}
    (h₁ : QEnt P Δ [Q] [d₁]) (h₂ : QEnt P Δ [Q] [d₂]) :
    QEqv P (d₁.subst ρ) (d₂.subst ρ) := by
  have hslot : ∀ p, SlotOKAt P p := fun p => qslot_ok h p
  obtain ⟨_, e₁, a₁⟩ := qclosed_rep h hρ (h₁.toBound hslot θ)
  obtain ⟨_, e₂, a₂⟩ := qclosed_rep h hρ (h₂.toBound hslot θ)
  obtain ⟨_, rfl, r₁⟩ := a₁.qsingle
  obtain ⟨_, rfl, r₂⟩ := a₂.qsingle
  obtain ⟨_, hb, r₁₂⟩ := (qclosed_unique h e₁ e₂).qsingle
  cases hb
  exact .trans r₁ (.trans r₁₂ (.symm r₂))

/-- **Quantified Lemma 6.1 under the strict overlap-rejection policy**. -/
theorem qlemma_6_1_strict (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn} {d₁ d₂ : QDict}
    (h₁ : StrictQEnt P Δ [Q] [d₁]) (h₂ : StrictQEnt P Δ [Q] [d₂]) :
    QEqv P (d₁.subst ρ) (d₂.subst ρ) :=
  qlemma_6_1 h hρ h₁.toQEnt h₂.toQEnt

/-- **Quantified Lemma 6.2 (ground cache soundness)**: a ground constraint solved closed without
givens yields a dictionary `QEqv`-equivalent to any derivation in any quantified context `Δ`
after closing `(θ, ρ)`. -/
theorem qlemma_6_2 (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn} (hg : ∀ t ∈ Q.args, t.Ground)
    {d₀ d : QDict} (h₀ : QEnt P [] [Q] [d₀]) (he : QEnt P Δ [Q] [d]) :
    QEqv P (d.subst ρ) d₀ := by
  have hslot : ∀ p, SlotOKAt P p := fun p => qslot_ok h p
  obtain ⟨_, e, a⟩ := qclosed_rep h hρ (he.toBound hslot θ)
  obtain ⟨_, rfl, r⟩ := a.qsingle
  have hQ : Q.subst θ = Q := by
    cases Q with
    | mk C ts =>
      simp only [Cn.subst, Cn.mk.injEq, true_and]
      conv => rhs; rw [← List.map_id ts]
      refine List.map_congr_left fun t ht => ?_
      rw [show t = t.subst .var from (Ty.subst_id t).symm, Ty.subst_comp]
      exact Ty.subst_agree fun n hn => absurd hn (hg t ht n)
  simp only [List.map_cons, List.map_nil, hQ] at e
  obtain ⟨_, hb, r'⟩ := (qclosed_unique h e h₀).qsingle
  cases hb
  exact .trans r r'

/-- **Quantified superclass diamond equivalence**: if two quantified closure paths `p₁` and `p₂`
from `Δ` (for example `BothTrans → LeftTrans → ∀ m. Monad m ⇒ Monad (t m)` and
`BothTrans → RightTrans → ∀ n. Monad n ⇒ Monad (t n)`) both serve `Q` at instantiations
`ts₁`, `ts₂` with entailed premises `es₁`, `es₂`, then under any valid closing `(θ, ρ)` the
two projected dictionaries are `QEqv`-equivalent. -/
theorem qdiamond_equiv (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn}
    {p₁ p₂ : QPath} {qs₁ qs₂ : QSpec} {ts₁ ts₂ : Nat → Ty} {es₁ es₂ : List QDict}
    (hcq₁ : QCloQ P Δ p₁ qs₁) (hs₁ : QServes P Q (qs₁.instHead ts₁))
    (he₁ : QEnt P Δ (qs₁.instPremises ts₁) es₁)
    (hcq₂ : QCloQ P Δ p₂ qs₂) (hs₂ : QServes P Q (qs₂.instHead ts₂))
    (he₂ : QEnt P Δ (qs₂.instPremises ts₂) es₂) :
    QEqv P ((p₁.eval es₁).subst ρ) ((p₂.eval es₂).subst ρ) :=
  qlemma_6_1 h hρ (.qgiven hcq₁ hs₁ he₁) (.qgiven hcq₂ hs₂ he₂)

/-- **Strict-policy diamond acceptance and equivalence**: when two quantified paths from `Δ`
satisfy `StrictQuantOk` (e.g. α-equivalent quantified superclasses in a diamond with no
competing global/structural candidate), BOTH paths are accepted by `StrictQEnt` and yield
`QEqv`-equivalent dictionaries after any valid closing `(θ, ρ)`. -/
theorem qdiamond_equiv_strict (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn}
    {p₁ p₂ : QPath} {qs₁ qs₂ : QSpec} {ts₁ ts₂ : Nat → Ty} {es₁ es₂ : List QDict}
    (hnoAtomic : ∀ d H, QClo P Δ d H → ¬ QServes P Q H)
    (hnoPrim : P.primC Q.cls = false)
    (hok : StrictQuantOk P Δ Q)
    (hcq₁ : QCloQ P Δ p₁ qs₁) (hs₁ : QServes P Q (qs₁.instHead ts₁))
    (he₁ : StrictQEnt P Δ (qs₁.instPremises ts₁) es₁)
    (hcq₂ : QCloQ P Δ p₂ qs₂) (hs₂ : QServes P Q (qs₂.instHead ts₂))
    (he₂ : StrictQEnt P Δ (qs₂.instPremises ts₂) es₂) :
    StrictQEnt P Δ [Q] [p₁.eval es₁] ∧
    StrictQEnt P Δ [Q] [p₂.eval es₂] ∧
    QEqv P ((p₁.eval es₁).subst ρ) ((p₂.eval es₂).subst ρ) := by
  have hd₁ : StrictQEnt P Δ [Q] [p₁.eval es₁] := .qgiven hnoAtomic hnoPrim hok hcq₁ hs₁ he₁
  have hd₂ : StrictQEnt P Δ [Q] [p₂.eval es₂] := .qgiven hnoAtomic hnoPrim hok hcq₂ hs₂ he₂
  exact ⟨hd₁, hd₂, qlemma_6_1_strict h hρ hd₁ hd₂⟩

/-- **T6(b) for quantified superclass entailment (`T6b_quant`)**:
conservative extension of `Flick.Elab.T6b`. Under `QCoherent` and `QSim`, any two elaborations
differing only in their quantified constraint derivations `QEnt P Δ qs ds₁` and `ds₂` agree
pointwise up to `QEqv` after any valid closing `(θ, ρ)`, and evaluate to the same observed
result. -/
theorem T6b_quant (h : QCoherent P lt slotLt clsLt instLt) {X : QExprs} (hsim : QSim P X)
    (s : X.Skel) {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict} (hρ : QCloses P Δ θ ρ)
    {qs : List Cn} {ds₁ ds₂ : List QDict}
    (h₁ : QEnt P Δ qs ds₁) (h₂ : QEnt P Δ qs ds₂)
    (o₁ : X.Ok s (ds₁.map (·.subst ρ))) (o₂ : X.Ok s (ds₂.map (·.subst ρ))) :
    All2 (QEqv P) (ds₁.map (·.subst ρ)) (ds₂.map (·.subst ρ)) ∧
      X.run s (ds₁.map (·.subst ρ)) = X.run s (ds₂.map (·.subst ρ)) := by
  have hslot : ∀ p, SlotOKAt P p := fun p => qslot_ok h p
  obtain ⟨_, e₁, a₁⟩ := qclosed_rep h hρ (h₁.toBound hslot θ)
  obtain ⟨_, e₂, a₂⟩ := qclosed_rep h hρ (h₂.toBound hslot θ)
  have a := All2.qtrans a₁ (All2.qtrans_symm (qclosed_unique h e₁ e₂) a₂)
  exact ⟨a, hsim s _ _ a o₁ o₂⟩

/-- **T6(b) for quantified superclass entailment under the strict overlap-rejection policy
(`T6b_quant_strict`)**. -/
theorem T6b_quant_strict (h : QCoherent P lt slotLt clsLt instLt) {X : QExprs} (hsim : QSim P X)
    (s : X.Skel) {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict} (hρ : QCloses P Δ θ ρ)
    {qs : List Cn} {ds₁ ds₂ : List QDict}
    (h₁ : StrictQEnt P Δ qs ds₁) (h₂ : StrictQEnt P Δ qs ds₂)
    (o₁ : X.Ok s (ds₁.map (·.subst ρ))) (o₂ : X.Ok s (ds₂.map (·.subst ρ))) :
    All2 (QEqv P) (ds₁.map (·.subst ρ)) (ds₂.map (·.subst ρ)) ∧
      X.run s (ds₁.map (·.subst ρ)) = X.run s (ds₂.map (·.subst ρ)) :=
  T6b_quant h hsim s hρ h₁.toQEnt h₂.toQEnt o₁ o₂

end Flick.Elab
