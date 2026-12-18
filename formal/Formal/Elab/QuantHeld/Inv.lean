import Formal.Elab.QuantHeld.Value

/-!
# Held quantified constraints: inverting dictionary values

A value's term decides the rule that built it: `qhd` and `qargs` split an application spine,
and quantified values are slots or lambdas, never applications.
-/

namespace Flick.Elab

/-- Head of a left-associated application spine. -/
def qhd : QDict → QDict
  | .ap f _ => qhd f
  | d => d

theorem qhd_qapps (f : QDict) (es : List QDict) : qhd (qapps f es) = qhd f := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih => exact ih (.ap f e)

/-- Arguments of a left-associated application spine. -/
def qargs : QDict → List QDict
  | .ap f e => qargs f ++ [e]
  | _ => []

theorem qargs_qapps (f : QDict) (es : List QDict) : qargs (qapps f es) = qargs f ++ es := by
  induction es generalizing f with
  | nil => simp [qapps]
  | cons e es ih =>
    show qargs (qapps (.ap f e) es) = _
    rw [ih]; simp [qargs]

theorem qhd_of_qargs_nil {f : QDict} (h : qargs f = []) : qhd f = f := by
  cases f <;> simp_all [qargs, qhd]

theorem qapps_inj {f g : QDict} {es es' : List QDict} (hf : qargs f = []) (hg : qargs g = [])
    (h : qapps f es = qapps g es') : f = g ∧ es = es' := by
  have h₁ := congrArg qhd h
  have h₂ := congrArg qargs h
  rw [qhd_qapps, qhd_qapps, qhd_of_qargs_nil hf, qhd_of_qargs_nil hg] at h₁
  rw [qargs_qapps, qargs_qapps, hf, hg] at h₂
  exact ⟨h₁, by simpa using h₂⟩

variable {P : HProg}

/-- Quantified values are slots or lambdas. -/
theorem SV.quant_shape {qs : QSpec2} {y : QDict} (h : SV P (.quant qs) y) :
    (∃ y' i, y = .slot y' i) ∨ (∃ n b, y = .lam n b) := by
  generalize hF : HF.quant qs = F at h
  cases h with
  | qslot => exact .inl ⟨_, _, rfl⟩
  | lam => exact .inr ⟨_, _, rfl⟩
  | _ => cases hF

theorem SV.quant_qargs {qs : QSpec2} {y : QDict} (h : SV P (.quant qs) y) : qargs y = [] := by
  rcases h.quant_shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem SV.quant_qhd {qs : QSpec2} {y : QDict} (h : SV P (.quant qs) y) : qhd y = y :=
  qhd_of_qargs_nil h.quant_qargs

theorem SV.inv_inst {c : Cn} {I : Nat} {ds : List QDict} (h : SV P (.plain c) (qapps (.inst I) ds)) :
    ∃ ins σ, P.insts I = some ins ∧ HServes P c (ins.at σ) ∧
      SVs P (ins.ctx.map (·.subst σ)) ds := by
  generalize hF : HF.plain c = F at h
  generalize hx : qapps (.inst I) ds = x at h
  cases h with
  | inst hI hs hl hds =>
    cases hF
    obtain ⟨h₁, rfl⟩ := qapps_inj rfl rfl hx
    cases h₁
    exact ⟨_, _, hI, hs, .of_inst hl hds⟩
  | strct => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | prim => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | slot => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | app hy =>
    have := congrArg qhd hx
    rw [qhd_qapps, qhd_qapps, hy.quant_qhd] at this
    rcases hy.quant_shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [qhd] at this
  | qslot => cases hF
  | lam => cases hF

theorem SV.inv_strct {c : Cn} {C : Nat} {τ : Ty} {ds : List QDict}
    (h : SV P (.plain c) (qapps (.strct C τ) ds)) :
    ∃ θ ts, P.base.structC C = true ∧ P.base.fields τ = some ts ∧
      HServes P c ⟨C, [τ.subst θ]⟩ ∧ SVs P (ts.map fun t => .plain ⟨C, [t.subst θ]⟩) ds := by
  generalize hF : HF.plain c = F at h
  generalize hx : qapps (.strct C τ) ds = x at h
  cases h with
  | strct hC hf hs hl hds =>
    cases hF
    obtain ⟨h₁, rfl⟩ := qapps_inj rfl rfl hx
    cases h₁
    exact ⟨_, _, hC, hf, hs, .of_strct hl hds⟩
  | inst => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | prim => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | slot => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | app hy =>
    have := congrArg qhd hx
    rw [qhd_qapps, qhd_qapps, hy.quant_qhd] at this
    rcases hy.quant_shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [qhd] at this
  | qslot => cases hF
  | lam => cases hF

theorem SV.inv_prim {c q : Cn} {p : Nat} (h : SV P (.plain c) (.prim p q)) :
    ∃ θ, P.base.primC q.cls = true ∧ P.base.prims q = some p ∧ HServes P c (q.subst θ) := by
  generalize hF : HF.plain c = F at h
  generalize hx : QDict.prim p q = x at h
  cases h with
  | prim hp hpr hs => cases hF; cases hx; exact ⟨_, hp, hpr, hs⟩
  | inst => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | strct => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | slot => cases hx
  | app hy =>
    have := congrArg qhd hx
    rw [qhd_qapps, hy.quant_qhd] at this
    rcases hy.quant_shape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [qhd] at this
  | qslot => cases hF
  | lam => cases hF

theorem SV.inv_qslot {qs : QSpec2} {y : QDict} {i : Nat} (h : SV P (.quant qs) (.slot y i)) :
    ∃ Q qsQ, SV P (.plain Q) y ∧ P.base.quantSuper Q i = some qsQ ∧ qs = qsQ.toQ2 := by
  generalize hF : HF.quant qs = F at h
  generalize hx : QDict.slot y i = x at h
  cases h with
  | qslot hy hq => cases hF; cases hx; exact ⟨_, _, hy, hq, rfl⟩
  | lam => simp [QDict.subst] at hx
  | _ => cases hF

theorem SV.inv_lam {qs : QSpec2} {n : Nat} {b : QDict} (h : SV P (.quant qs) (.lam n b)) :
    ∃ (Δ : List HG) (qs₀ : QSpec2) (b₀ : QDict) (θ : Nat → Ty) (ρ : Nat → QDict),
      qs = qs₀.subst θ ∧ n = qs₀.prems.length ∧ b = b₀.subst (liftD n ρ) ∧
      HEnt P (qs₀.bodyGivens Δ) [.plain qs₀.head] [b₀] ∧ SVClose P Δ θ ρ := by
  generalize hF : HF.quant qs = F at h
  generalize hx : QDict.lam n b = x at h
  cases h with
  | lam hb hρ =>
    cases hF
    simp only [QDict.subst, QDict.lam.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, hb, hρ⟩
  | qslot => cases hx
  | _ => cases hF

/-- Inversion of a plain value whose spine starts with a slot: a plain superclass projection,
or a quantified superclass projection applied to values for its premises. -/
theorem SV.inv_slotApp {c : Cn} {y : QDict} {i : Nat} {es : List QDict}
    (h : SV P (.plain c) (qapps (.slot y i) es)) :
    (es = [] ∧ ∃ Q S, SV P (.plain Q) y ∧ P.base.plainSuper Q i = some S ∧ HServes P c S) ∨
    (∃ Q qsQ ts, SV P (.plain Q) y ∧ P.base.quantSuper Q i = some qsQ ∧
      SVs P (qsQ.toQ2.instPrems ts) es ∧ HServes P c (qsQ.toQ2.instHead ts)) := by
  generalize hF : HF.plain c = F at h
  generalize hx : qapps (.slot y i) es = x at h
  cases h with
  | slot hy hS hs =>
    cases hF
    obtain ⟨h₁, rfl⟩ := qapps_inj (es := es) (es' := []) rfl rfl hx
    cases h₁
    exact .inl ⟨rfl, _, _, hy, hS, hs⟩
  | app hy hl hes hs =>
    cases hF
    obtain ⟨rfl, rfl⟩ := qapps_inj rfl hy.quant_qargs hx
    obtain ⟨Q, qsQ, hQ, hq, rfl⟩ := hy.inv_qslot
    exact .inr ⟨Q, qsQ, _, hQ, hq, ⟨by simpa [QSpec2.instPrems] using hl, hes⟩, hs⟩
  | inst => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | strct => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | prim => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | qslot => cases hF
  | lam => cases hF

/-- Inversion of a plain value whose spine starts with a lambda. -/
theorem SV.inv_lamApp {c : Cn} {n : Nat} {b : QDict} {es : List QDict}
    (h : SV P (.plain c) (qapps (.lam n b) es)) :
    ∃ qs ts, SV P (.quant qs) (.lam n b) ∧ SVs P (qs.instPrems ts) es ∧
      HServes P c (qs.instHead ts) := by
  generalize hF : HF.plain c = F at h
  generalize hx : qapps (.lam n b) es = x at h
  cases h with
  | app hy hl hes hs =>
    cases hF
    obtain ⟨rfl, rfl⟩ := qapps_inj rfl hy.quant_qargs hx
    exact ⟨_, _, hy, ⟨by simpa [QSpec2.instPrems] using hl, hes⟩, hs⟩
  | inst => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | strct => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | prim => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | slot => have := congrArg qhd hx; simp [qhd_qapps, qhd] at this
  | qslot => cases hF
  | lam => cases hF

/-- A plain value that applies a lambda reduces to a plain value. -/
theorem SV.beta_plain {c : Cn} {n : Nat} {b : QDict} {es : List QDict}
    (h : SV P (.plain c) (qapps (.lam n b) es)) : SV P (.plain c) (b.subst (dinst es)) := by
  obtain ⟨qs, ts, hl, hes, hc⟩ := h.inv_lamApp
  obtain ⟨Δ, qs₀, b₀, θ, ρ, rfl, rfl, rfl, hb, hρ⟩ := hl.inv_lam
  exact (SV.beta hb hρ hes).serves hc

end Flick.Elab
