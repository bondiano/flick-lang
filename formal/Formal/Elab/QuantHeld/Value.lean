import Formal.Elab.QuantHeld.Subst

/-!
# Held quantified constraints: dictionary values

`SV P F x`: `x` is a dictionary value for the form `F`, as the program builds it: an instance,
structural or primitive dictionary over values for its context; a plain or quantified superclass
slot of a value; a quantified value applied to values for its premises; or a dictionary lambda
whose body is a derivation closed by values (`lam`). Dictionary substitution leaves the types
inside `strct` and `prim` terms alone, so their terms keep the declared type and their forms
carry it substituted, as `QEqv.strctSub` and `QEqv.primSub` relate them.

`HEnt.sv` (the fundamental lemma): a derivation under `Δ`, closed by types `θ` and values `ρ` for
`Δ`, is a value. A held dictionary is such a value: the one its construction site built, closed
by the values in scope there.
-/

namespace Flick.Elab

/-- Dictionary values of a form. A list of values (`SVs`) is spelled out in the constructors as
equal lengths and pointwise values, so that induction reaches every element. -/
inductive SV (P : HProg) : HF → QDict → Prop
  | inst {c : Cn} {I : Nat} {ins : HInst} {σ : Nat → Ty} {ds : List QDict} :
      P.insts I = some ins → HServes P c (ins.at σ) → ds.length = ins.ctx.length →
      (∀ (j : Nat) (F : HF) (d : QDict), (ins.ctx.map (·.subst σ))[j]? = some F →
        ds[j]? = some d → SV P F d) →
      SV P (.plain c) (qapps (.inst I) ds)
  | strct {c : Cn} {C : Nat} {τ : Ty} {θ : Nat → Ty} {ts : List Ty} {ds : List QDict} :
      P.base.structC C = true → P.base.fields τ = some ts → HServes P c ⟨C, [τ.subst θ]⟩ →
      ds.length = ts.length →
      (∀ (j : Nat) (t : Ty) (d : QDict), ts[j]? = some t → ds[j]? = some d →
        SV P (.plain ⟨C, [t.subst θ]⟩) d) →
      SV P (.plain c) (qapps (.strct C τ) ds)
  | prim {c q : Cn} {p : Nat} {θ : Nat → Ty} : P.base.primC q.cls = true →
      P.base.prims q = some p → HServes P c (q.subst θ) → SV P (.plain c) (.prim p q)
  | slot {c Q : Cn} {i : Nat} {S : Cn} {y : QDict} : SV P (.plain Q) y →
      P.base.plainSuper Q i = some S → HServes P c S → SV P (.plain c) (.slot y i)
  | app {c : Cn} {qs : QSpec2} {ts : Nat → Ty} {y : QDict} {es : List QDict} :
      SV P (.quant qs) y → es.length = qs.prems.length →
      (∀ (j : Nat) (F : HF) (d : QDict), (qs.instPrems ts)[j]? = some F → es[j]? = some d →
        SV P F d) →
      HServes P c (qs.instHead ts) → SV P (.plain c) (qapps y es)
  | qslot {Q : Cn} {i : Nat} {qs : QSpec} {y : QDict} : SV P (.plain Q) y →
      P.base.quantSuper Q i = some qs → SV P (.quant qs.toQ2) (.slot y i)
  | lam {Δ : List HG} {qs : QSpec2} {b : QDict} {θ : Nat → Ty} {ρ : Nat → QDict} :
      HEnt P (qs.bodyGivens Δ) [.plain qs.head] [b] →
      (∀ (k : Nat) (g : HG), Δ[k]? = some g → SV P (g.form.subst θ) (ρ k)) →
      SV P (.quant (qs.subst θ)) ((QDict.lam qs.prems.length b).subst ρ)

/-- Pointwise dictionary values of a list of forms. -/
def SVs (P : HProg) (Fs : List HF) (ds : List QDict) : Prop :=
  ds.length = Fs.length ∧ ∀ (j : Nat) (F : HF) (d : QDict), Fs[j]? = some F → ds[j]? = some d →
    SV P F d

/-- Types `θ` and dictionary values `ρ` close the assumptions `Δ`. -/
def SVClose (P : HProg) (Δ : List HG) (θ : Nat → Ty) (ρ : Nat → QDict) : Prop :=
  ∀ k g, Δ[k]? = some g → SV P (g.form.subst θ) (ρ k)

variable {P : HProg}

theorem SVs.length_eq {Fs : List HF} {ds : List QDict} (h : SVs P Fs ds) :
    ds.length = Fs.length := h.1

theorem SVs.get {Fs : List HF} {ds : List QDict} (h : SVs P Fs ds) {k : Nat} {F : HF}
    {d : QDict} (hF : Fs[k]? = some F) (hd : ds[k]? = some d) : SV P F d := h.2 k F d hF hd

theorem SVs.nil : SVs P [] [] := ⟨rfl, fun _ _ _ h => by simp at h⟩

theorem SVs.cons {F : HF} {d : QDict} {Fs : List HF} {ds : List QDict} (hd : SV P F d)
    (h : SVs P Fs ds) : SVs P (F :: Fs) (d :: ds) := by
  refine ⟨by simp [h.1], fun j F' d' hF hd' => ?_⟩
  cases j with
  | zero => simp at hF hd'; subst hF; subst hd'; exact hd
  | succ j => exact h.get (by simpa using hF) (by simpa using hd')

theorem SVs.head {F : HF} {d : QDict} {Fs : List HF} {ds : List QDict}
    (h : SVs P (F :: Fs) (d :: ds)) : SV P F d := h.get (k := 0) rfl rfl

theorem SVs.tail {F : HF} {d : QDict} {Fs : List HF} {ds : List QDict}
    (h : SVs P (F :: Fs) (d :: ds)) : SVs P Fs ds :=
  ⟨by simpa using h.1, fun j F' d' hF hd => h.get (k := j + 1) (by simpa using hF)
    (by simpa using hd)⟩

theorem SVs.getD {Fs : List HF} {ds : List QDict} (h : SVs P Fs ds) {k : Nat} {F : HF}
    (hF : Fs[k]? = some F) : SV P F (ds.getD k (.var 0)) := by
  have hk : k < ds.length := by
    rw [h.length_eq]; exact (List.getElem?_eq_some_iff.mp hF).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact h.get hF (List.getElem?_eq_getElem hk)

theorem SVs.split {Fs₁ Fs₂ : List HF} {ds : List QDict} (h : SVs P (Fs₁ ++ Fs₂) ds) :
    SVs P Fs₁ (ds.take Fs₁.length) ∧ SVs P Fs₂ (ds.drop Fs₁.length) := by
  induction Fs₁ generalizing ds with
  | nil => exact ⟨by simpa using SVs.nil, by simpa using h⟩
  | cons F Fs₁ ih =>
    cases ds with
    | nil => exact absurd h.1 (by simp)
    | cons d ds =>
      obtain ⟨a, b⟩ := ih h.tail
      exact ⟨.cons h.head a, b⟩

theorem SV.inst' {c : Cn} {I : Nat} {ins : HInst} {σ : Nat → Ty} {ds : List QDict}
    (hI : P.insts I = some ins) (hs : HServes P c (ins.at σ))
    (hds : SVs P (ins.ctx.map (·.subst σ)) ds) : SV P (.plain c) (qapps (.inst I) ds) :=
  .inst hI hs (by simpa using hds.1) hds.2

theorem SV.strct' {c : Cn} {C : Nat} {τ : Ty} {θ : Nat → Ty} {ts : List Ty} {ds : List QDict}
    (hC : P.base.structC C = true) (hf : P.base.fields τ = some ts)
    (hs : HServes P c ⟨C, [τ.subst θ]⟩)
    (hds : SVs P (ts.map fun t => .plain ⟨C, [t.subst θ]⟩) ds) :
    SV P (.plain c) (qapps (.strct C τ) ds) :=
  .strct hC hf hs (by simpa using hds.1) fun j t d ht hd =>
    hds.get (by simp [ht]) hd

theorem SV.app' {c : Cn} {qs : QSpec2} {ts : Nat → Ty} {y : QDict} {es : List QDict}
    (hy : SV P (.quant qs) y) (hes : SVs P (qs.instPrems ts) es)
    (hs : HServes P c (qs.instHead ts)) : SV P (.plain c) (qapps y es) :=
  .app hy (by simpa [QSpec2.instPrems] using hes.1) hes.2 hs

theorem SVs.of_inst {ins : HInst} {σ : Nat → Ty} {ds : List QDict}
    (hl : ds.length = ins.ctx.length)
    (h : ∀ (j : Nat) (F : HF) (d : QDict), (ins.ctx.map (·.subst σ))[j]? = some F →
      ds[j]? = some d → SV P F d) : SVs P (ins.ctx.map (·.subst σ)) ds :=
  ⟨by simpa using hl, h⟩

theorem SVs.of_strct {C : Nat} {θ : Nat → Ty} {ts : List Ty} {ds : List QDict}
    (hl : ds.length = ts.length)
    (h : ∀ (j : Nat) (t : Ty) (d : QDict), ts[j]? = some t → ds[j]? = some d →
      SV P (.plain ⟨C, [t.subst θ]⟩) d) :
    SVs P (ts.map fun t => .plain ⟨C, [t.subst θ]⟩) ds := by
  refine ⟨by simpa using hl, fun j F d hF hd => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hF
  obtain ⟨t, ht, rfl⟩ := hF
  exact h j t d ht hd

theorem SVs.of_app {qs : QSpec2} {ts : Nat → Ty} {es : List QDict}
    (hl : es.length = qs.prems.length)
    (h : ∀ (j : Nat) (F : HF) (d : QDict), (qs.instPrems ts)[j]? = some F → es[j]? = some d →
      SV P F d) : SVs P (qs.instPrems ts) es :=
  ⟨by simpa [QSpec2.instPrems] using hl, h⟩

/-- A plain value serves every constraint its own serves. -/
theorem SV.serves {c c' : Cn} {x : QDict} (h : SV P (.plain c') x) (hs : HServes P c c') :
    SV P (.plain c) x := by
  cases h with
  | inst hI hs' hl hds => exact .inst hI (hs.trans hs') hl hds
  | strct hC hf hs' hl hds => exact .strct hC hf (hs.trans hs') hl hds
  | prim hp hpr hs' => exact .prim hp hpr (hs.trans hs')
  | slot hy hS hs' => exact .slot hy hS (hs.trans hs')
  | app hy hl hes hs' => exact .app hy hl hes (hs.trans hs')

/-- The values of an instance's context close its assumptions at `σ`. -/
theorem SVs.close_inst {ins : HInst} {σ : Nat → Ty} {ds : List QDict}
    (h : SVs P (ins.ctx.map (·.subst σ)) ds) : SVClose P ins.givens σ (argsQ ds) := by
  intro k g hg
  simp only [HInst.givens, List.getElem?_map, Option.map_eq_some_iff] at hg
  obtain ⟨F, hF, rfl⟩ := hg
  exact h.getD (by simp [hF])

/-! ### The fundamental lemma -/

theorem HClo.sv {Δ : List HG} {d : QDict} {H : Cn} (h : HClo P Δ d H)
    {θ : Nat → Ty} {ρ : Nat → QDict} (hρ : SVClose P Δ θ ρ) :
    SV P (.plain (H.subst θ)) (d.subst ρ) := by
  induction h with
  | given hk hf =>
    have := hρ _ _ hk
    rw [hf] at this
    exact this
  | super _ hS ih => exact .slot ih (QProg.plainSuper_subst θ hS) (Cn.Serves.refl _)

theorem HCloQ.sv {Δ : List HG} {p : HPath} {Ps : List HF} {H : Cn} (h : HCloQ P Δ p Ps H)
    {θ : Nat → Ty} {ρ : Nat → QDict} (hρ : SVClose P Δ θ ρ) :
    ∀ {es}, SVs P (Ps.map (·.subst θ)) es →
      SV P (.plain (H.subst θ)) ((p.subst ρ).eval es) := by
  induction h with
  | @given k g qs ts hk hf =>
    intro es hes
    have hv := hρ _ _ hk
    rw [hf] at hv
    rw [← QSpec2.instPrems_subst] at hes
    simp only [HPath.subst, HPath.eval, QDict.subst]
    exact .app' hv hes (Cn.Serves.of_eq (QSpec2.instHead_subst qs ts θ))
  | @ofPlain d c i qs ts hc hq =>
    intro es hes
    have hv : SV P (.quant (qs.subst θ).toQ2) (.slot (d.subst ρ) i) :=
      .qslot (hc.sv hρ) (QProg.quantSuper_subst θ hq)
    have hes' : SVs P ((qs.subst θ).toQ2.instPrems fun j => (ts j).subst θ) es := by
      rw [QSpec.toQ2_instPrems, QSpec.instPremises_subst]
      simpa [List.map_map, Function.comp_def, HF.subst] using hes
    simp only [HPath.subst, HPath.eval]
    exact .app' hv hes' (Cn.Serves.of_eq (QSpec.instHead_subst qs ts θ))
  | plainSuper _ hS ih =>
    intro es hes
    exact .slot (ih hes) (QProg.plainSuper_subst θ hS) (Cn.Serves.refl _)
  | @quantSuper p Ps H i qs ts _ hq ih =>
    intro es hes
    rw [List.map_append] at hes
    obtain ⟨h₁, h₂⟩ := hes.split
    rw [List.length_map] at h₁ h₂
    have hv : SV P (.quant (qs.subst θ).toQ2) (.slot ((p.subst ρ).eval (es.take Ps.length)) i) :=
      .qslot (ih h₁) (QProg.quantSuper_subst θ hq)
    have hes' : SVs P ((qs.subst θ).toQ2.instPrems fun j => (ts j).subst θ)
        (es.drop Ps.length) := by
      rw [QSpec.toQ2_instPrems, QSpec.instPremises_subst]
      simpa [List.map_map, Function.comp_def, HF.subst] using h₂
    simp only [HPath.subst, HPath.eval]
    exact .app' hv hes' (Cn.Serves.of_eq (QSpec.instHead_subst qs ts θ))

/-- **Fundamental lemma**: a derivation closed by values is a value. -/
theorem HEnt.sv {Δ : List HG} {Fs : List HF} {ds : List QDict}
    (h : HEnt P Δ Fs ds) :
    ∀ {θ ρ}, SVClose P Δ θ ρ → SVs P (Fs.map (·.subst θ)) (ds.map (·.subst ρ)) := by
  induction h with
  | nil => intro _ _ _; exact .nil
  | cons _ _ ih₁ ih₂ =>
    intro θ ρ hρ
    exact .cons (ih₁ hρ).head (ih₂ hρ)
  | given hc hs =>
    intro θ ρ hρ
    exact .cons ((hc.sv hρ).serves (hs.subst θ)) .nil
  | qgiven hq hs _ ih =>
    intro θ ρ hρ
    have hv := hq.sv hρ (ih hρ)
    rw [← HPath.eval_subst] at hv
    exact .cons (hv.serves (hs.subst θ)) .nil
  | prim hp hpr =>
    intro θ ρ _
    exact .cons (.prim hp hpr (Cn.Serves.refl _)) .nil
  | @strct Δ C τ ts ds hC hf _ ih =>
    intro θ ρ hρ
    have hds := ih hρ
    simp only [List.map_map, Function.comp_def, HF.subst, Cn.subst, List.map_cons,
      List.map_nil] at hds
    simp only [List.map_cons, List.map_nil, HF.subst, Cn.subst, qapps_subst, QDict.subst]
    exact .cons (.strct' hC hf (Cn.Serves.refl _) hds) .nil
  | @inst Δ Q I ins σ ds hI hs _ ih =>
    intro θ ρ hρ
    have hctx : (ins.ctx.map (·.subst σ)).map (·.subst θ) =
        ins.ctx.map (·.subst fun n => (σ n).subst θ) := by
      simp [List.map_map, Function.comp_def, HF.subst_comp]
    have hat : (ins.at σ).subst θ = ins.at fun n => (σ n).subst θ := by
      simp [HInst.at, Cn.subst, List.map_map, Function.comp_def, Ty.subst_comp]
    simp only [List.map_cons, List.map_nil, HF.subst, qapps_subst, QDict.subst]
    refine .cons (.inst' hI (hat ▸ hs.subst θ) ?_) .nil
    rw [← hctx]
    exact ih hρ
  | lam hb _ =>
    intro θ ρ hρ
    exact .cons (.lam hb hρ) .nil
  | qdirect hk hf =>
    intro θ ρ hρ
    have hv := hρ _ _ hk
    rw [hf] at hv
    exact .cons hv .nil

/-- A dictionary lambda that is a value, applied to values for its premises at `ts`, reduces to
a value for its head at `ts`. -/
theorem SV.beta {Δ : List HG} {qs : QSpec2} {b : QDict} {θ : Nat → Ty}
    {ρ : Nat → QDict} (hb : HEnt P (qs.bodyGivens Δ) [.plain qs.head] [b])
    (hρ : SVClose P Δ θ ρ) {ts : Nat → Ty} {es : List QDict}
    (hes : SVs P ((qs.subst θ).instPrems ts) es) :
    SV P (.plain ((qs.subst θ).instHead ts))
      ((b.subst (liftD qs.prems.length ρ)).subst (dinst es)) := by
  have hlen : es.length = qs.prems.length := by
    rw [hes.length_eq]; simp [QSpec2.instPrems, QSpec2.subst]
  rw [← hlen, QDict.subst_liftD_dinst]
  have hclose : SVClose P (qs.bodyGivens Δ) (quantSubst qs.k ts θ) (appendD es ρ) := by
    intro k g hg
    rcases QSpec2.bodyGivens_form qs Δ ts θ k g hg with ⟨hk, hF⟩ | ⟨hk, g', hg', hF⟩
    · have hk' : k < es.length := by omega
      simp only [appendD, hk', ↓reduceDIte]
      exact hes.get hF (List.getElem?_eq_getElem hk')
    · simp only [appendD, show ¬ k < qs.prems.length by omega, ↓reduceDIte, hF, hlen]
      exact hρ _ _ hg'
  have hv := hb.sv hclose
  simp only [List.map_cons, List.map_nil, HF.subst, QSpec2.head_quantSubst] at hv
  exact hv.head

end Flick.Elab
