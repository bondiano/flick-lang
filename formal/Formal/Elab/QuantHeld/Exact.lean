import Formal.Elab.QuantHeld.Bisim

/-!
# Held quantified constraints: exact equality without lambdas

A closed derivation whose dictionaries contain no lambda (`QDict.Plain`) solves plain constraints
only, through instances whose contexts are plain. It is a `QEnt` derivation in the plain part of
the program (`HProg.plainPart`), so `qclosed_unique` makes two of them `QEqv`, and `qeqv_sem`
gives them equal semantics. Where a dictionary holds lambdas, relatedness (`Rel`) is what
coherence gives.
-/

namespace Flick.Elab

/-- The plain constraints of a context, if every entry is plain. -/
def plainCtx : List HF → Option (List Cn)
  | [] => some []
  | .plain c :: Fs => (plainCtx Fs).map (c :: ·)
  | .quant _ :: _ => none

/-- The plain part of a program: its instances whose contexts are plain. -/
def HProg.plainPart (P : HProg) : QProg :=
  { P.base with
    insts := fun I => (P.insts I).bind fun ins =>
      (plainCtx ins.ctx).map fun cs => ⟨ins.cls, ins.head, cs, ins.slots⟩ }

variable {P : HProg}

theorem plain_map_inj {cs₁ cs₂ : List Cn} (h : cs₁.map HF.plain = cs₂.map HF.plain) :
    cs₁ = cs₂ := by
  induction cs₁ generalizing cs₂ with
  | nil => cases cs₂ <;> simp_all
  | cons c cs₁ ih =>
    cases cs₂ with
    | nil => simp at h
    | cons c' cs₂ =>
      simp only [List.map_cons, List.cons.injEq, HF.plain.injEq] at h
      rw [h.1, ih h.2]

theorem plainCtx_map {Fs : List HF} {σ : Nat → Ty} :
    ∀ {cs : List Cn}, Fs.map (·.subst σ) = cs.map .plain →
      ∃ cs₀, plainCtx Fs = some cs₀ ∧ cs = cs₀.map (·.subst σ) := by
  induction Fs with
  | nil => intro cs h; cases cs <;> simp_all [plainCtx]
  | cons F Fs ih =>
    intro cs h
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hF, hs⟩ := h
      obtain ⟨cs₀, h₀, rfl⟩ := ih hs
      cases F with
      | plain c' =>
        simp only [HF.subst, HF.plain.injEq] at hF
        exact ⟨c' :: cs₀, by simp [plainCtx, h₀], by simp [hF]⟩
      | quant _ => simp [HF.subst] at hF

theorem qapps_plain {f : QDict} {ds : List QDict} (h : (qapps f ds).Plain) :
    f.Plain ∧ ∀ d ∈ ds, d.Plain := by
  induction ds generalizing f with
  | nil => exact ⟨h, by simp⟩
  | cons d ds ih =>
    obtain ⟨⟨hf, hd⟩, hds⟩ := ih (f := .ap f d) h
    exact ⟨hf, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hd, hds⟩⟩

theorem HClo.not_closed {d : QDict} {H : Cn} (h : HClo P [] d H) : False := by
  induction h with
  | given hk => simp at hk
  | super _ _ ih => exact ih

theorem HCloQ.not_closed {p : HPath} {Ps : List HF} {H : Cn} (h : HCloQ P [] p Ps H) : False := by
  induction h with
  | given hk => simp at hk
  | ofPlain hc => exact hc.not_closed
  | plainSuper _ _ ih => exact ih
  | quantSuper _ _ ih => exact ih

/-- A closed derivation without lambdas is a derivation of the plain part. -/
theorem HEnt.toPlain {Δ : List HG} {Fs : List HF} {ds : List QDict} (h : HEnt P Δ Fs ds) :
    Δ = [] → (∀ d ∈ ds, d.Plain) → ∃ cs, Fs = cs.map .plain ∧ QEnt P.plainPart [] cs ds := by
  induction h with
  | nil => intro _ _; exact ⟨[], rfl, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    intro hΔ hpl
    obtain ⟨cs₁, hF₁, e₁⟩ := ih₁ hΔ (by simp_all)
    obtain ⟨cs₂, rfl, e₂⟩ := ih₂ hΔ (by simp_all)
    match cs₁, hF₁ with
    | [c], hF₁ =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hF₁
      subst hF₁
      exact ⟨c :: cs₂, rfl, .cons e₁ e₂⟩
  | given hc => intro hΔ; subst hΔ; exact hc.not_closed.elim
  | qgiven hq => intro hΔ; subst hΔ; exact hq.not_closed.elim
  | prim hp hpr => intro _ _; exact ⟨[_], rfl, .prim hp hpr⟩
  | @strct Δ C τ ts ds hC hf _ ih =>
    intro hΔ hpl
    have hds := (qapps_plain (hpl _ (List.mem_singleton_self _))).2
    obtain ⟨cs, hF, e⟩ := ih hΔ hds
    have hcs : cs = ts.map fun t => ⟨C, [t]⟩ := plain_map_inj (by rw [← hF]; simp)
    subst hcs
    exact ⟨[⟨C, [τ]⟩], rfl, .strct hC hf e⟩
  | @inst Δ Q I ins σ ds hI hs _ ih =>
    intro hΔ hpl
    have hds := (qapps_plain (hpl _ (List.mem_singleton_self _))).2
    obtain ⟨cs, hF, e⟩ := ih hΔ hds
    obtain ⟨cs₀, h₀, rfl⟩ := plainCtx_map hF
    have hI' : P.plainPart.insts I = some ⟨ins.cls, ins.head, cs₀, ins.slots⟩ := by
      simp [HProg.plainPart, hI, h₀]
    exact ⟨[Q], rfl, .inst (ins := ⟨ins.cls, ins.head, cs₀, ins.slots⟩) hI' hs e⟩
  | lam => intro _ hpl; exact (hpl _ (List.mem_singleton_self _)).elim
  | qdirect hk => intro hΔ; subst hΔ; simp at hk

/-- **Exact equality without lambdas (`held_exact`)**: two closed derivations of the same forms
whose dictionaries contain no lambda are pointwise `QEqv` in the plain part, under the
`QCoherent` conditions of that part. -/
theorem held_exact {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
    {clsLt instLt : Nat → Nat → Prop} (hQ : QCoherent P.plainPart lt slotLt clsLt instLt)
    {Fs : List HF} {ds₁ ds₂ : List QDict} (h₁ : HEnt P [] Fs ds₁) (h₂ : HEnt P [] Fs ds₂)
    (p₁ : ∀ d ∈ ds₁, d.Plain) (p₂ : ∀ d ∈ ds₂, d.Plain) : All2 (QEqv P.plainPart) ds₁ ds₂ := by
  obtain ⟨cs₁, hF₁, e₁⟩ := h₁.toPlain rfl p₁
  obtain ⟨cs₂, hF₂, e₂⟩ := h₂.toPlain rfl p₂
  obtain rfl := plain_map_inj (hF₁.symm.trans hF₂)
  exact qclosed_unique hQ e₁ e₂

/-- **`held_exact` in the semantics**: the two dictionaries translate to semantically equal
terms of λFlick⁺ under any realization of the plain part. -/
theorem held_exact_sem {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
    {clsLt instLt : Nat → Nat → Prop} (hQ : QCoherent P.plainPart lt slotLt clsLt instLt)
    {N : Names} {root : Roots} (hR : QRealRun P.plainPart N root)
    {Fs : List HF} {ds₁ ds₂ : List QDict} (h₁ : HEnt P [] Fs ds₁) (h₂ : HEnt P [] Fs ds₂)
    (p₁ : ∀ d ∈ ds₁, d.Plain) (p₂ : ∀ d ∈ ds₂, d.Plain) :
    All2 (fun d₁ d₂ => SemEq root (trQDt N id d₁) (trQDt N id d₂)) ds₁ ds₂ := by
  have h := held_exact hQ h₁ h₂ p₁ p₂
  clear h₁ h₂ p₁ p₂
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (qeqv_sem hR e) ih

/-- **`held_exact` under the strict relation with `FLICK-T115`.** -/
theorem held_exact_strict {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
    {clsLt instLt : Nat → Nat → Prop} (hQ : QCoherent P.plainPart lt slotLt clsLt instLt)
    {Fs : List HF} {ds₁ ds₂ : List QDict} (h₁ : StrictHEnt P [] Fs ds₁)
    (h₂ : StrictHEnt P [] Fs ds₂) (p₁ : ∀ d ∈ ds₁, d.Plain) (p₂ : ∀ d ∈ ds₂, d.Plain) :
    All2 (QEqv P.plainPart) ds₁ ds₂ :=
  held_exact hQ h₁.toHEnt h₂.toHEnt p₁ p₂

end Flick.Elab
