import Formal.Elab.QuantHeld.Eval

/-!
# Held quantified constraints: relatedness and coherence

`Rel P c x y`: the dictionaries `x` and `y` for `c` are related, the greatest relation whose
pairs both evaluate to the same instance with related context arguments, to structural
dictionaries of one class with related fields, or to one primitive dictionary (`Obs`).
Quantified arguments are related when their applications to every pair of premise values are;
closed derivations are such values (`HEnt.sv_closed`).

`sv_rel` is the core: under `HCoherent` and `Evaluates`, any two values of one constraint are
related. `held_coherent` follows: two derivations of the same forms, closed by values, give
related dictionaries, whatever their assumptions, held or not, quantified or rank 2. A held
dictionary is such a value: the one its construction site built (`held_value`).
-/

namespace Flick.Elab

/-- Dictionaries for the forms of one context entry at two instantiations, related through `R`:
plain ones at a common query, quantified ones on every pair of premise values. -/
def ArgRel (P : HProg) (R : Cn → QDict → QDict → Prop) : HF → HF → QDict → QDict → Prop
  | .plain c₁, .plain c₂, d₁, d₂ => ∃ q, HServes P q c₁ ∧ HServes P q c₂ ∧ R q d₁ d₂
  | .quant qs₁, .quant qs₂, d₁, d₂ =>
    ∀ ts es, SVs P (qs₁.instPrems ts) es → SVs P (qs₂.instPrems ts) es →
      ∃ q, HServes P q (qs₁.instHead ts) ∧ HServes P q (qs₂.instHead ts) ∧
        R q (qapps d₁ es) (qapps d₂ es)
  | _, _, _, _ => False

/-- One observation of two dictionaries for `c`: both evaluate to the same instance with related
context arguments, to structural dictionaries of one class with related fields, or to one
primitive dictionary. -/
def Obs (P : HProg) (R : Cn → QDict → QDict → Prop) (c : Cn) (x y : QDict) : Prop :=
  (∃ (I : Nat) (ins : HInst) (σ₁ σ₂ : Nat → Ty) (ds₁ ds₂ : List QDict), P.insts I = some ins ∧ Ev P x (qapps (.inst I) ds₁) ∧
    Ev P y (qapps (.inst I) ds₂) ∧ HServes P c (ins.at σ₁) ∧ HServes P c (ins.at σ₂) ∧
    ds₁.length = ins.ctx.length ∧ ds₂.length = ins.ctx.length ∧
    ∀ (j : Nat) (F : HF) (d₁ d₂ : QDict), ins.ctx[j]? = some F → ds₁[j]? = some d₁ → ds₂[j]? = some d₂ →
      ArgRel P R (F.subst σ₁) (F.subst σ₂) d₁ d₂) ∨
  (∃ (C : Nat) (τ₁ τ₂ : Ty) (θ₁ θ₂ : Nat → Ty) (ts₁ ts₂ : List Ty) (ds₁ ds₂ : List QDict),
    P.base.structC C = true ∧
    P.base.fields τ₁ = some ts₁ ∧ P.base.fields τ₂ = some ts₂ ∧
    Ev P x (qapps (.strct C τ₁) ds₁) ∧ Ev P y (qapps (.strct C τ₂) ds₂) ∧
    HServes P c ⟨C, [τ₁.subst θ₁]⟩ ∧ HServes P c ⟨C, [τ₂.subst θ₂]⟩ ∧
    ts₁.length = ts₂.length ∧ ds₁.length = ts₁.length ∧ ds₂.length = ts₂.length ∧
    ∀ (j : Nat) (t₁ t₂ : Ty) (d₁ d₂ : QDict), ts₁[j]? = some t₁ → ts₂[j]? = some t₂ → ds₁[j]? = some d₁ →
      ds₂[j]? = some d₂ →
      ∃ q, HServes P q ⟨C, [t₁.subst θ₁]⟩ ∧ HServes P q ⟨C, [t₂.subst θ₂]⟩ ∧ R q d₁ d₂) ∨
  (∃ (p : Nat) (q₁ q₂ : Cn) (θ₁ θ₂ : Nat → Ty), P.base.primC q₁.cls = true ∧ P.base.prims q₁ = some p ∧
    P.base.prims q₂ = some p ∧ Ev P x (.prim p q₁) ∧ Ev P y (.prim p q₂) ∧
    q₁.subst θ₁ = q₂.subst θ₂)

/-- **Relatedness**: the greatest relation closed under `Obs`, a coinductive bisimulation. -/
def Rel (P : HProg) (c : Cn) (x y : QDict) : Prop :=
  ∃ R : Cn → QDict → QDict → Prop, (∀ c x y, R c x y → Obs P R c x y) ∧ R c x y

/-- Relatedness of dictionaries for a form: quantified ones on every list of premise values. -/
def RelF (P : HProg) : HF → QDict → QDict → Prop
  | .plain c, x, y => Rel P c x y
  | .quant qs, x, y =>
    ∀ ts es, SVs P (qs.instPrems ts) es → Rel P (qs.instHead ts) (qapps x es) (qapps y es)

/-- Pointwise relatedness of dictionary lists for a list of forms. -/
def RelsF (P : HProg) (Fs : List HF) (xs ys : List QDict) : Prop :=
  xs.length = Fs.length ∧ ys.length = Fs.length ∧
    ∀ (j : Nat) (F : HF) (x y : QDict), Fs[j]? = some F → xs[j]? = some x → ys[j]? = some y →
      RelF P F x y

variable {P : HProg}

theorem ArgRel.mono {R R' : Cn → QDict → QDict → Prop} (hR : ∀ c x y, R c x y → R' c x y)
    {F₁ F₂ : HF} {d₁ d₂ : QDict} (h : ArgRel P R F₁ F₂ d₁ d₂) : ArgRel P R' F₁ F₂ d₁ d₂ := by
  cases F₁ <;> cases F₂ <;> simp only [ArgRel] at h ⊢
  · obtain ⟨q, h₁, h₂, r⟩ := h; exact ⟨q, h₁, h₂, hR _ _ _ r⟩
  · intro ts es e₁ e₂
    obtain ⟨q, h₁, h₂, r⟩ := h ts es e₁ e₂
    exact ⟨q, h₁, h₂, hR _ _ _ r⟩

theorem Obs.mono {R R' : Cn → QDict → QDict → Prop} (hR : ∀ c x y, R c x y → R' c x y)
    {c : Cn} {x y : QDict} (h : Obs P R c x y) : Obs P R' c x y := by
  rcases h with ⟨I, ins, σ₁, σ₂, ds₁, ds₂, hI, e₁, e₂, s₁, s₂, l₁, l₂, ha⟩ |
    ⟨C, τ₁, τ₂, θ₁, θ₂, ts₁, ts₂, ds₁, ds₂, hC, f₁, f₂, e₁, e₂, s₁, s₂, lt, l₁, l₂, ha⟩ | hp
  · exact .inl ⟨I, ins, σ₁, σ₂, ds₁, ds₂, hI, e₁, e₂, s₁, s₂, l₁, l₂,
      fun j F d₁ d₂ hF h₁ h₂ => (ha j F d₁ d₂ hF h₁ h₂).mono hR⟩
  · refine .inr (.inl ⟨C, τ₁, τ₂, θ₁, θ₂, ts₁, ts₂, ds₁, ds₂, hC, f₁, f₂, e₁, e₂, s₁, s₂, lt, l₁,
      l₂, fun j t₁ t₂ d₁ d₂ g₁ g₂ h₁ h₂ => ?_⟩)
    obtain ⟨q, a, b, r⟩ := ha j t₁ t₂ d₁ d₂ g₁ g₂ h₁ h₂
    exact ⟨q, a, b, hR _ _ _ r⟩
  · exact .inr (.inr hp)

/-- `Rel` is itself closed under `Obs`: it is the greatest such relation. -/
theorem Rel.unfold {c : Cn} {x y : QDict} (h : Rel P c x y) : Obs P (Rel P) c x y := by
  obtain ⟨R, hR, r⟩ := h
  exact (hR c x y r).mono fun c x y r => ⟨R, hR, r⟩

theorem serves_eq_of_inv {Q H : Cn} (h : HServes P Q H)
    (hv : ∀ j, P.base.clsVar Q.cls j = .inv) : H = Q := by
  obtain ⟨hc, hl, -, -, hi⟩ := h
  obtain ⟨Qc, Qa⟩ := Q
  obtain ⟨Hc, Ha⟩ := H
  simp only at hc hl hi hv
  subst hc
  congr 1
  apply List.ext_getElem?
  intro j
  cases hq : Qa[j]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hq ⊢
    omega
  | some q =>
    cases hh : Ha[j]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hh
      have := (List.getElem?_eq_some_iff.mp hq).1
      omega
    | some h' => rw [hi j q h' hq hh (.inl (hv j))]

/-- **Any two values of one constraint are related.** -/
theorem sv_rel (hC : HCoherent P) (hE : Evaluates P) {c : Cn} {x y : QDict}
    (hx : SV P (.plain c) x) (hy : SV P (.plain c) y) : Rel P c x y := by
  refine ⟨fun c x y => SV P (.plain c) x ∧ SV P (.plain c) y, ?_, hx, hy⟩
  rintro c x y ⟨hx, hy⟩
  obtain ⟨h₁, e₁⟩ := hE c x hx
  obtain ⟨h₂, e₂⟩ := hE c y hy
  have v₁ := e₁.sv hC hx
  have v₂ := e₂.sv hC hy
  rcases e₁.isHead with ⟨I₁, ds₁, rfl⟩ | ⟨C₁, τ₁, ds₁, rfl⟩ | ⟨p₁, q₁, rfl⟩ <;>
    rcases e₂.isHead with ⟨I₂, ds₂, rfl⟩ | ⟨C₂, τ₂, ds₂, rfl⟩ | ⟨p₂, q₂, rfl⟩
  · obtain ⟨ins, σ₁, hI₁, s₁, a₁⟩ := v₁.inv_inst
    obtain ⟨ins₂, σ₂, hI₂, s₂, a₂⟩ := v₂.inv_inst
    obtain rfl := hC.k1' hI₁ hI₂ s₁ s₂
    rw [hI₁] at hI₂; cases hI₂
    refine .inl ⟨I₁, ins, σ₁, σ₂, ds₁, ds₂, hI₁, e₁, e₂, s₁, s₂, by simpa using a₁.1,
      by simpa using a₂.1, fun j F d₁ d₂ hF hd₁ hd₂ => ?_⟩
    have hco := hC.ctx_coserve hI₁ s₁ s₂ F (List.mem_of_getElem? hF)
    have w₁ : SV P (F.subst σ₁) d₁ := a₁.get (by simp [hF]) hd₁
    have w₂ : SV P (F.subst σ₂) d₂ := a₂.get (by simp [hF]) hd₂
    cases F with
    | plain c' =>
      simp only [HF.subst, CoServed] at hco w₁ w₂ ⊢
      obtain ⟨q, q₁, q₂⟩ := hco
      exact ⟨q, q₁, q₂, w₁.serves q₁, w₂.serves q₂⟩
    | quant qs =>
      simp only [HF.subst, CoServed] at hco w₁ w₂ ⊢
      intro ts es f₁ f₂
      obtain ⟨q, q₁, q₂⟩ := hco ts
      exact ⟨q, q₁, q₂, .app' w₁ f₁ q₁, .app' w₂ f₂ q₂⟩
  · obtain ⟨ins, σ, hI, s₁, -⟩ := v₁.inv_inst
    obtain ⟨θ, ts, hC', hf, s₂, -⟩ := v₂.inv_strct
    exact (hC.k6struct hC' (hC.fields_subst hf) hI s₂ s₁).elim
  · obtain ⟨ins, σ, hI, s₁, -⟩ := v₁.inv_inst
    obtain ⟨θ, hp, -, s₂⟩ := v₂.inv_prim
    exact (hC.k6prim hp hI (s₁.1.trans s₂.1.symm)).elim
  · obtain ⟨θ, ts, hC', hf, s₁, -⟩ := v₁.inv_strct
    obtain ⟨ins, σ, hI, s₂, -⟩ := v₂.inv_inst
    exact (hC.k6struct hC' (hC.fields_subst hf) hI s₁ s₂).elim
  · obtain ⟨θ₁, ts₁, hC₁, f₁, s₁, a₁⟩ := v₁.inv_strct
    obtain ⟨θ₂, ts₂, -, f₂, s₂, a₂⟩ := v₂.inv_strct
    have hc₁ : C₁ = c.cls := s₁.1
    have hc₂ : C₂ = c.cls := s₂.1
    subst hc₁
    obtain ⟨cc, ca⟩ := c
    simp only at hc₂
    subst hc₂
    obtain ⟨a, rfl⟩ : ∃ a, ca = [a] := by
      have hl : ca.length = 1 := s₁.2.1
      match ca, hl with
      | [a], _ => exact ⟨a, rfl⟩
    obtain ⟨hlen, hq⟩ := hC.fields_serves hC₁ (hC.fields_subst f₁) (hC.fields_subst f₂) s₁ s₂
    simp only [List.length_map] at hlen
    refine .inr (.inl ⟨C₂, τ₁, τ₂, θ₁, θ₂, ts₁, ts₂, ds₁, ds₂, hC₁, f₁, f₂, e₁, e₂, s₁, s₂, hlen,
      by simpa using a₁.1, by simpa using a₂.1, fun j t₁ t₂ d₁ d₂ g₁ g₂ h₁ h₂ => ?_⟩)
    obtain ⟨q, q₁, q₂⟩ := hq j (t₁.subst θ₁) (t₂.subst θ₂) (by simp [g₁]) (by simp [g₂])
    have w₁ : SV P (.plain ⟨C₂, [t₁.subst θ₁]⟩) d₁ := a₁.get (by simp [g₁]) h₁
    have w₂ : SV P (.plain ⟨C₂, [t₂.subst θ₂]⟩) d₂ := a₂.get (by simp [g₂]) h₂
    exact ⟨q, q₁, q₂, w₁.serves q₁, w₂.serves q₂⟩
  · obtain ⟨θ, ts, hC', -, s₁, -⟩ := v₁.inv_strct
    obtain ⟨θ', hp, -, s₂⟩ := v₂.inv_prim
    have hcls : C₁ = q₂.cls := s₁.1.trans s₂.1.symm
    rw [hcls, hC.primStruct hp] at hC'
    cases hC'
  · obtain ⟨θ, hp, -, s₁⟩ := v₁.inv_prim
    obtain ⟨ins, σ, hI, s₂, -⟩ := v₂.inv_inst
    exact (hC.k6prim hp hI (s₂.1.trans s₁.1.symm)).elim
  · obtain ⟨θ', hp, -, s₁⟩ := v₁.inv_prim
    obtain ⟨θ, ts, hC', -, s₂, -⟩ := v₂.inv_strct
    have hcls : C₂ = q₁.cls := s₂.1.trans s₁.1.symm
    rw [hcls, hC.primStruct hp] at hC'
    cases hC'
  · obtain ⟨θ₁, hp₁, hr₁, s₁⟩ := v₁.inv_prim
    obtain ⟨θ₂, hp₂, hr₂, s₂⟩ := v₂.inv_prim
    have hcls : q₁.cls = c.cls := s₁.1
    have e₁' := serves_eq_of_inv s₁ fun j => hcls ▸ hC.primVar hp₁ j
    have e₂' := serves_eq_of_inv s₂ fun j => (s₂.1 : q₂.cls = c.cls) ▸ hC.primVar hp₂ j
    have hp : p₁ = p₂ := by
      have a := hC.prims_subst (θ := θ₁) hr₁
      have b := hC.prims_subst (θ := θ₂) hr₂
      rw [e₁'] at a; rw [e₂'] at b
      rw [a] at b; cases b; rfl
    subst hp
    exact .inr (.inr ⟨p₁, q₁, q₂, θ₁, θ₂, hp₁, hr₁, hr₂, e₁, e₂, e₁'.trans e₂'.symm⟩)

theorem sv_relF (hC : HCoherent P) (hE : Evaluates P) {F : HF} {x y : QDict}
    (hx : SV P F x) (hy : SV P F y) : RelF P F x y := by
  cases F with
  | plain c => exact sv_rel hC hE hx hy
  | quant qs =>
    intro ts es hes
    exact sv_rel hC hE (.app' hx hes (Cn.Serves.refl _)) (.app' hy hes (Cn.Serves.refl _))

/-- A closed derivation is a value. -/
theorem HEnt.sv_closed {Fs : List HF} {ds : List QDict} (h : HEnt P [] Fs ds) : SVs P Fs ds := by
  have := h.sv (θ := .var) (ρ := .var) fun k g hg => by simp at hg
  simpa [HF.subst_id, QDict.subst_id] using this

/-- **Held dictionaries are construction-site values**: the dictionary a constructor holds,
derived at its construction site under that site's assumptions and closed by values for them,
is a value of the held form. -/
theorem held_value {Δ : List HG} {F : HF} {d : QDict} {θ : Nat → Ty} {ρ : Nat → QDict}
    (h : HEnt P Δ [F] [d]) (hρ : SVClose P Δ θ ρ) : SV P (F.subst θ) (d.subst ρ) :=
  (h.sv hρ).head

/-- **Coherence of held and rank-2 quantified evidence**: two derivations of the same forms,
closed by values, give pointwise related dictionaries. -/
theorem held_coherent (hC : HCoherent P) (hE : Evaluates P) {Δ : List HG} {Fs : List HF}
    {ds₁ ds₂ : List QDict} {θ : Nat → Ty} {ρ : Nat → QDict}
    (h₁ : HEnt P Δ Fs ds₁) (h₂ : HEnt P Δ Fs ds₂) (hρ : SVClose P Δ θ ρ) :
    RelsF P (Fs.map (·.subst θ)) (ds₁.map (·.subst ρ)) (ds₂.map (·.subst ρ)) := by
  have v₁ := h₁.sv hρ
  have v₂ := h₂.sv hρ
  exact ⟨v₁.1, v₂.1, fun j F x y hF hx hy => sv_relF hC hE (v₁.get hF hx) (v₂.get hF hy)⟩

/-- Simulation hypothesis for `T6b_held`: filling holes with related dictionaries preserves the
observed result. -/
def HSim (P : HProg) (X : QExprs) : Prop :=
  ∀ (s : X.Skel) (Fs : List HF) (ds ds' : List QDict), RelsF P Fs ds ds' → X.Ok s ds → X.Ok s ds' →
    X.run s ds = X.run s ds'

/-- **T6(b) for held and rank-2 quantified evidence (`T6b_held`)**: two elaborations differing
only in their derivations agree pointwise up to `RelsF` after any closing by values, and
evaluate to the same observed result. -/
theorem T6b_held (hC : HCoherent P) (hE : Evaluates P) {X : QExprs} (hsim : HSim P X)
    (s : X.Skel) {Δ : List HG} {Fs : List HF} {ds₁ ds₂ : List QDict} {θ : Nat → Ty}
    {ρ : Nat → QDict} (hρ : SVClose P Δ θ ρ) (h₁ : HEnt P Δ Fs ds₁) (h₂ : HEnt P Δ Fs ds₂)
    (o₁ : X.Ok s (ds₁.map (·.subst ρ))) (o₂ : X.Ok s (ds₂.map (·.subst ρ))) :
    RelsF P (Fs.map (·.subst θ)) (ds₁.map (·.subst ρ)) (ds₂.map (·.subst ρ)) ∧
      X.run s (ds₁.map (·.subst ρ)) = X.run s (ds₂.map (·.subst ρ)) := by
  have r := held_coherent hC hE h₁ h₂ hρ
  exact ⟨r, hsim s _ _ _ r o₁ o₂⟩

/-- **`T6b_held` under the strict relation with `FLICK-T114` (`T6b_held_strict`).** -/
theorem T6b_held_strict (hC : HCoherent P) (hE : Evaluates P) {X : QExprs} (hsim : HSim P X)
    (s : X.Skel) {Δ : List HG} {Fs : List HF} {ds₁ ds₂ : List QDict} {θ : Nat → Ty}
    {ρ : Nat → QDict} (hρ : SVClose P Δ θ ρ) (h₁ : StrictHEnt P Δ Fs ds₁)
    (h₂ : StrictHEnt P Δ Fs ds₂)
    (o₁ : X.Ok s (ds₁.map (·.subst ρ))) (o₂ : X.Ok s (ds₂.map (·.subst ρ))) :
    RelsF P (Fs.map (·.subst θ)) (ds₁.map (·.subst ρ)) (ds₂.map (·.subst ρ)) ∧
      X.run s (ds₁.map (·.subst ρ)) = X.run s (ds₂.map (·.subst ρ)) :=
  T6b_held hC hE hsim s hρ h₁.toHEnt h₂.toHEnt o₁ o₂

end Flick.Elab
