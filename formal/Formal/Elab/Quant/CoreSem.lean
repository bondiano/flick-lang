import Formal.Elab.CoreDictSem
import Formal.Elab.QuantSuper
import Formal.Elab.Quant.Coherence

/-!
# Operational soundness of `QEqv` in λFlick⁺ (`CoreSem`)

Connects the quantified elaboration coherence calculus (`QDict`, `QEnt`, `QEqv`, `qdiamond_equiv`)
directly to the core λFlick⁺ operational semantics (`CoreEval.Eval`, `CoreEval.SemEq`,
`QuantSuper.quantSuper_eval`, `CoreDictSem`):

- `trQDt N δ d`: translates `QDict` into core `Flick.Tm`, mapping `QDict.lam n b` to `lamsC n`
  and `QDict.ap` to `.app`.
- `QRealRun P N root`: realizes a `QProg`'s instance, structural, and primitive globals in `root`
  (with quantified superclass slots holding `lamsC n` bodies).
- `qent_eval`: every closed derivation `QEnt P [] qs ds` evaluates by pure steps `PStep` to values.
- `qeqv_sem`: every `QEqv P d d'` preserves operational evaluation values (`SemEq root`).
- `qdiamond_eval_eq`: under `QCoherent` and `QRealRun`, any two quantified diamond derivations
  evaluate in λFlick⁺ to the exact same value after a valid closing `(θ, ρ)`.
-/

namespace Flick.Elab

/-- Translation of a `QDict` term into core λFlick⁺ `Flick.Tm`, mapping `QDict.lam n b` to
`lamsC n (trQDt N (dext n δ) b)`. -/
def trQDt (N : Names) (δ : Nat → Nat) : QDict → Flick.Tm
  | .var k => .var (δ k)
  | .slot d i => .proj (trQDt N δ d) (N.slot i)
  | .inst I => .glob (N.inst I)
  | .strct C τ => .glob (N.strct C τ)
  | .prim p q => .glob (N.prim p q)
  | .ap d e => .app (trQDt N δ d) (trQDt N δ e)
  | .lam n b => lamsC n (trQDt N (dext n δ) b)

/-- Realization of a `QProg`'s dictionary globals in a λFlick⁺ `Roots` table, extending
`RealRun` to quantified superclass slots (`ins.slots[i]? = some (.lam n s)` translates directly
to `lamsC n (trQDt N (dext n (dext ins.ctx.length id)) s)`). -/
structure QRealRun (P : QProg) (N : Names) (root : Roots) : Prop where
  inst : ∀ {I : Nat} {ins : QInst}, P.insts I = some ins → ∃ r,
    root.glob (N.inst I) =
      some (lamsC ins.ctx.length (.drec (N.cls ins.cls ins.head.length) r)) ∧
    ∀ (i : Nat) (s : QDict), ins.slots[i]? = some s →
      r.field (N.slot i) = some (trQDt N (dext ins.ctx.length id) s)
  strct : ∀ {C : Nat} {τ : Ty} {ts : List Ty}, P.structC C = true → P.fields τ = some ts → ∃ r,
    root.glob (N.strct C τ) = some (lamsC ts.length (.drec (N.cls C 1) r)) ∧
    ∀ (i : Nat) (S : Cn), (P.supers C)[i]? = some (SuperDecl.plain S) →
      r.field (N.slot i) = some (trQDt N (dext ts.length id)
        (qapps (.strct S.cls τ) ((List.range ts.length).map fun k => .slot (.var k) i)))
  strctSub : ∀ {C : Nat} {τ : Ty} {ts : List Ty} {θ : Nat → Ty},
    P.structC C = true → P.fields τ = some ts →
    root.glob (N.strct C (τ.subst θ)) = root.glob (N.strct C τ)
  strctLe : ∀ {C : Nat} {τ₁ τ₂ : Ty} {ts₁ ts₂ : List Ty},
    P.structC C = true → P.fields τ₁ = some ts₁ → P.fields τ₂ = some ts₂ →
    (∃ τ, QServes P ⟨C, [τ]⟩ ⟨C, [τ₁]⟩ ∧ QServes P ⟨C, [τ]⟩ ⟨C, [τ₂]⟩) →
    root.glob (N.strct C τ₁) = root.glob (N.strct C τ₂)
  prim : ∀ {q : Cn} {p : Nat}, P.primC q.cls = true → P.prims q = some p →
    ∃ v, root.glob (N.prim p q) = some v ∧ Value v
  primSub : ∀ {q : Cn} {p : Nat} {θ : Nat → Ty}, P.primC q.cls = true → P.prims q = some p →
    root.glob (N.prim p (q.subst θ)) = root.glob (N.prim p q)

variable {P : QProg} {N : Names} {root : Roots}

theorem trQDt_qapps (δ : Nat → Nat) (f : QDict) (ds : List QDict) :
    trQDt N δ (qapps f ds) = appsC (trQDt N δ f) (ds.map (trQDt N δ)) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => exact ih (.ap f d)

theorem trQDt_subst_plain {δ δ' : Nat → Nat} {σ : Nat → Flick.Tm} {ρ : Nat → QDict}
    (h : ∀ k, σ (δ k) = trQDt N δ' (ρ k)) {s : QDict} (hpl : s.Plain) :
    (trQDt N δ s).subst σ = trQDt N δ' (s.subst ρ) := by
  induction s with
  | var k => exact h k
  | slot d i ih => simp only [trQDt, Flick.Tm.subst, QDict.subst, ih hpl]
  | ap d e ihd ihe => simp only [trQDt, Flick.Tm.subst, QDict.subst, ihd hpl.1, ihe hpl.2]
  | inst _ | strct _ _ | prim _ _ => rfl
  | lam _ _ => exact hpl.elim

theorem trQDt_sem_plain (δ : Nat → Nat) {σ σ' : Nat → Flick.Tm}
    (h : ∀ j, SemEq root (σ j) (σ' j)) {s : QDict} (hpl : s.Plain) :
    SemEq root ((trQDt N δ s).subst σ) ((trQDt N δ s).subst σ') := by
  induction s with
  | var k => exact h _
  | slot d i ih => exact semEq_proj (ih hpl) _
  | ap d e ihd ihe => exact semEq_app (ihd hpl.1) (ihe hpl.2)
  | inst _ | strct _ _ | prim _ _ => exact SemEq.refl _
  | lam _ _ => exact hpl.elim

/-- **Every closed quantified entailment evaluates in λFlick⁺.** -/
theorem qent_eval (hR : QRealRun P N root) (δ : Nat → Nat) {qs : List Cn} {ds : List QDict}
    (h : QEnt P [] qs ds) : ∃ vs, All2 (fun d v => Eval root (trQDt N δ d) v) ds vs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨vs₁, a₁⟩ := ih₁
    obtain ⟨vs₂, a₂⟩ := ih₂
    cases a₁ with
    | cons r a => cases a; exact ⟨_, .cons r a₂⟩
  | given hc _ => exact hc.not_nil.elim
  | qgiven hcq _ _ => exact hcq.not_nil.elim
  | prim h₁ h₂ =>
    obtain ⟨v, hg, hv⟩ := hR.prim h₁ h₂
    exact ⟨[v], .cons ⟨.step (.glob1 hg) .refl, hv⟩ .nil⟩
  | strct h₁ h₂ hds ih =>
    obtain ⟨vs, a⟩ := ih
    obtain ⟨r, hg, -⟩ := hR.strct h₁ h₂
    have ev := eval_body hg a.map_left (by simpa using hds.get.1)
    exact ⟨_, .cons (by rw [trQDt_qapps]; exact ev) .nil⟩
  | inst h₁ _ hds ih =>
    obtain ⟨vs, a⟩ := ih
    obtain ⟨r, hg, -⟩ := hR.inst h₁
    have ev := eval_body hg a.map_left (by simpa using hds.get.1)
    exact ⟨_, .cons (by rw [trQDt_qapps]; exact ev) .nil⟩

/-- Operational soundness of `QEqv.beta` for a plain body `b` applied to closed derivations `es`. -/
theorem qbeta_sem (hR : QRealRun P N root) {n : Nat} {b : QDict} (hpl : b.Plain)
    {qs : List Cn} {es : List QDict} (hlen : es.length = n) (hes : QEnt P [] qs es) :
    SemEq root (appsC (lamsC n (trQDt N (dext n id) b)) (es.map (trQDt N id)))
      (trQDt N id (b.subst (dinst es))) := by
  subst hlen
  obtain ⟨vs, a⟩ := qent_eval hR id hes
  have hvl : vs.length = es.length := a.length.symm
  have hargs : All2 (fun a v => Star (PStep root) a v ∧ Value v) (es.map (trQDt N id)) vs :=
    a.map_left
  have hchain : Star (PStep root)
      (appsC (lamsC (es.map (trQDt N id)).length (trQDt N (dext es.length id) b))
        (es.map (trQDt N id)))
      ((trQDt N (dext es.length id) b).subst (Flick.inst vs.reverse)) :=
    beta_chain hargs (trQDt N (dext es.length id) b)
  rw [List.length_map] at hchain
  refine (SemEq.of_star hchain).trans ?_
  rw [← trQDt_subst_plain (δ := dext es.length id)
    (σ := fun j => if j < es.length then trQDt N id (dinst es (es.length - 1 - j))
      else .var (j - es.length)) (fun k => ?_) hpl]
  · refine trQDt_sem_plain _ (fun j => ?_) hpl
    simp only [Flick.inst, List.length_reverse, hvl]
    split
    · rename_i hj
      have hk : es.length - 1 - j < es.length := by omega
      have hk' : es.length - 1 - j < vs.length := by omega
      simp only [List.getElem_reverse, dinst, hk, ↓reduceDIte]
      have e : vs.length - 1 - j = es.length - 1 - j := by omega
      simp only [e]
      exact (SemEq.of_eval (a.get _ hk hk')).symm
    · exact var_sem _ _
  · unfold dext
    split
    · rename_i hk
      rw [ite_eq_left (by omega)]
      congr 2; omega
    · rename_i hk
      simp only [id, ite_eq_right (by omega : ¬ (k - es.length + es.length < es.length)),
        Nat.add_sub_cancel, dinst, dite_eq_right hk, trQDt]

/-- Operational soundness of plain slot unfolding on a global `λ^l. drec c r`. -/
theorem qslot_body_plain (hR : QRealRun P N root) {g l c : Nat} {r : Flick.Tm} {lab : Label}
    {s : QDict} (hpl : s.Plain)
    (hg : root.glob g = some (lamsC l (.drec c r)))
    (hf : r.field lab = some (trQDt N (dext l id) s)) {qs : List Cn} {ds : List QDict}
    (hds : QEnt P [] qs ds) (hl : ds.length = l) :
    SemEq root (.proj (appsC (.glob g) (ds.map (trQDt N id))) lab)
      (trQDt N id (s.subst (argsQ ds))) := by
  obtain ⟨vs, a⟩ := qent_eval hR id hds
  have hvl : vs.length = l := a.length ▸ hl
  have ev := eval_body hg a.map_left (by simpa using hl)
  refine (semEq_proj (SemEq.of_eval ev) lab).trans
    ((show SemEq root _ _ from fun v => eval_proj (Tm.field_subst hf _)).trans ?_)
  rw [← trQDt_subst_plain (δ := dext l id)
    (σ := fun j => if j < l then trQDt N id (argsQ ds (l - 1 - j)) else .var 0)
    (fun k => ?_) hpl]
  · refine trQDt_sem_plain _ (fun j => ?_) hpl
    simp only [Flick.inst, List.length_reverse, hvl]
    split
    · rename_i hj
      have hk : l - 1 - j < ds.length := by omega
      have hk' : l - 1 - j < vs.length := by omega
      simp only [List.getElem_reverse, argsQ, getD_lt hk]
      have e : vs.length - 1 - j = l - 1 - j := by omega
      simp only [e]
      exact (SemEq.of_eval (a.get _ hk hk')).symm
    · exact var_sem _ _
  · unfold dext
    split
    · rename_i hk; rw [ite_eq_left (by omega)]; congr 2; omega
    · rename_i hk
      simp only [id, Nat.sub_add_cancel (Nat.le_of_not_lt hk), ite_eq_right hk]
      simp [argsQ, trQDt, List.getD, List.getElem?_eq_none (by omega : ds.length ≤ k)]

/-- Helper: substituting `Flick.inst vs_es.reverse` after `liftS n (Flick.inst vs_ds.reverse)`
on a variable index `j`. -/
theorem liftS_inst_comp (n l : Nat) (vs_es vs_ds : List Flick.Tm)
    (hes : vs_es.length = n) (hds : vs_ds.length = l) (j : Nat) :
    (liftS n (Flick.inst vs_ds.reverse) j).subst (Flick.inst vs_es.reverse) =
      if h1 : j < n then vs_es.reverse[j]'(by simp [hes]; exact h1)
      else if h2 : j - n < l then vs_ds.reverse[j - n]'(by simp [hds]; exact h2)
      else .var (j - n - l) := by
  unfold liftS
  by_cases h1 : j < n
  · rw [ite_eq_left h1, dite_eq_left h1]
    simp only [Flick.Tm.subst, Flick.inst, List.length_reverse, hes, h1, ↓reduceDIte]
  · rw [ite_eq_right h1, dite_eq_right h1, Flick.Tm.subst_rename]
    simp only [Flick.inst, List.length_reverse, hds]
    by_cases h2 : j - n < l
    · rw [dite_eq_left h2]
      apply Flick.Tm.subst_fix
      intro m _
      simp only [Function.comp_def, Flick.inst, List.length_reverse, hes,
        show ¬ (m + n < n) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · rw [dite_eq_right h2]
      simp only [Flick.Tm.subst, Function.comp_def, Flick.inst, List.length_reverse, hes,
        show ¬ (j - n - l + n < n) by omega, ↓reduceDIte, Nat.add_sub_cancel]

theorem semEq_appsC_left {a b : Flick.Tm} (h : SemEq root a b) (args : List Flick.Tm) :
    SemEq root (appsC a args) (appsC b args) := by
  induction args generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (semEq_app h (SemEq.refl x))

/-- Operational soundness of quantified slot projection + application (`quantSuper_eval` +
`beta_chain`) on a global `λ^l. drec c r` whose slot `lab` holds `lamsC n (trQDt ... s)`. -/
theorem qslot_body_quant (hR : QRealRun P N root) {g l n c : Nat} {r : Flick.Tm} {lab : Label}
    {s : QDict} (hpl : s.Plain)
    (hg : root.glob g = some (lamsC l (.drec c r)))
    (hf : r.field lab = some (lamsC n (trQDt N (dext n (dext l id)) s)))
    {qs pqs : List Cn} {ds es : List QDict}
    (hds : QEnt P [] qs ds) (hl : ds.length = l)
    (hes : QEnt P [] pqs es) (hn : es.length = n) :
    SemEq root
      (appsC (.proj (appsC (.glob g) (ds.map (trQDt N id))) lab) (es.map (trQDt N id)))
      (trQDt N id (s.subst (appendD es (argsQ ds)))) := by
  obtain ⟨vs_ds, a_ds⟩ := qent_eval hR id hds
  obtain ⟨vs_es, a_es⟩ := qent_eval hR id hes
  have hvdl : vs_ds.length = l := a_ds.length ▸ hl
  have hvel : vs_es.length = n := a_es.length ▸ hn
  have ev_d := eval_body hg a_ds.map_left (by simpa using hl)
  have hproj_rec : SemEq root
      (appsC (.proj (appsC (.glob g) (ds.map (trQDt N id))) lab) (es.map (trQDt N id)))
      (appsC (.proj (.drec c (r.subst (Flick.inst vs_ds.reverse))) lab) (es.map (trQDt N id))) :=
    semEq_appsC_left (semEq_proj (SemEq.of_eval ev_d) lab) (es.map (trQDt N id))
  have hf_sub : (r.subst (Flick.inst vs_ds.reverse)).field lab =
      some (lamsC (es.map (trQDt N id)).length
        ((trQDt N (dext n (dext l id)) s).subst (liftS n (Flick.inst vs_ds.reverse)))) := by
    have := Tm.field_subst hf (Flick.inst vs_ds.reverse)
    rw [lamsC_subst] at this
    simpa [hn] using this
  have hqeval := quantSuper_eval (c := c) hf_sub a_es.map_left
  rw [Flick.Tm.subst_subst] at hqeval
  refine hproj_rec.trans ((SemEq.of_star hqeval).trans ?_)
  let σ_target : Nat → Flick.Tm := fun j =>
    if j < n then trQDt N id (appendD es (argsQ ds) (n - 1 - j))
    else if j - n < l then trQDt N id (appendD es (argsQ ds) (n + (l - 1 - (j - n))))
    else .var 0
  have hsub_eq : (trQDt N (dext n (dext l id)) s).subst σ_target =
      trQDt N id (s.subst (appendD es (argsQ ds))) := by
    refine trQDt_subst_plain (fun k => ?_) hpl
    simp only [dext]
    by_cases hk1 : k < n
    · simp only [hk1, ↓reduceIte, σ_target, show n - 1 - k < n by omega]
      congr 2; omega
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k - n < l
      · simp only [hk2, ↓reduceIte, σ_target,
          show ¬ (l - 1 - (k - n) + n < n) by omega,
          Nat.add_sub_cancel, show l - 1 - (k - n) < l by omega]
        congr 2; omega
      · simp only [hk2, ↓reduceIte, id, σ_target,
          show ¬ (k - n - l + l + n < n) by omega,
          Nat.add_sub_cancel, show ¬ (k - n - l + l < l) by omega]
        simp only [appendD, dite_eq_right (by omega : ¬ k < es.length), argsQ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : ds.length ≤ k - es.length), Option.getD_none, trQDt]; rfl
  rw [← hsub_eq]
  refine trQDt_sem_plain _ (fun j => ?_) hpl
  rw [liftS_inst_comp n l vs_es vs_ds hvel hvdl j]
  simp only [σ_target]
  by_cases h1 : j < n
  · rw [dite_eq_left h1, ite_eq_left h1]
    have hk : n - 1 - j < es.length := by omega
    have hk' : n - 1 - j < vs_es.length := by omega
    simp only [List.getElem_reverse, appendD, hk, ↓reduceDIte]
    have e : vs_es.length - 1 - j = n - 1 - j := by omega
    simp only [e]
    exact (SemEq.of_eval (a_es.get _ hk hk')).symm
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j - n < l
    · rw [dite_eq_left h2, ite_eq_left h2]
      have hk : l - 1 - (j - n) < ds.length := by omega
      have hk' : l - 1 - (j - n) < vs_ds.length := by omega
      simp only [List.getElem_reverse, appendD,
        dite_eq_right (by omega : ¬ n + (l - 1 - (j - n)) < es.length),
        show n + (l - 1 - (j - n)) - es.length = l - 1 - (j - n) by omega,
        argsQ, getD_lt hk]
      have e : vs_ds.length - 1 - (j - n) = l - 1 - (j - n) := by omega
      simp only [e]
      exact (SemEq.of_eval (a_ds.get _ hk hk')).symm
    · rw [dite_eq_right h2, ite_eq_right h2]
      exact var_sem _ _

/-- **`QEqv` preserves operational values in λFlick⁺**:
every pair of `QEqv`-equivalent quantified dictionaries evaluates to the exact same values
under `PStep` (`CoreEval.SemEq`). -/
theorem qeqv_sem (hR : QRealRun P N root) {d d' : QDict} (h : QEqv P d d') :
    SemEq root (trQDt N id d) (trQDt N id d') := by
  induction h with
  | refl => exact SemEq.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | slot _ ih => exact semEq_proj ih _
  | ap _ _ ih₁ ih₂ => exact semEq_app ih₁ ih₂
  | beta hpl hlen hes =>
    simpa [trQDt, trQDt_qapps] using qbeta_sem hR hpl hlen hes
  | @instSlot I ins i s σ ds hI hsl hpl hds =>
    obtain ⟨r, hg, hf⟩ := hR.inst hI
    simp only [trQDt, trQDt_qapps]
    exact qslot_body_plain hR hpl hg (hf i s hsl) hds (by simpa using hds.get.1)
  | @quantInstSlot I ins i n s σ ds pqs es hI hsl hpl hds hlen hes =>
    obtain ⟨r, hg, hf⟩ := hR.inst hI
    simp only [trQDt, trQDt_qapps]
    exact qslot_body_quant hR hpl hg (hf i (.lam n s) hsl) hds (by simpa using hds.get.1) hes hlen
  | @strctSlot C τ ts i S ds hC hS hfl hds =>
    obtain ⟨r, hg, hf⟩ := hR.strct hC hfl
    have hl : ds.length = ts.length := by simpa using hds.get.1
    have hpl : (qapps (.strct S.cls τ)
        ((List.range ts.length).map fun k => QDict.slot (.var k) i)).Plain := by
      refine QDict.Plain.qapps trivial fun d hd => ?_
      simp only [List.mem_map] at hd
      obtain ⟨_, _, rfl⟩ := hd; trivial
    have hsb := qslot_body_plain hR hpl hg (hf i S hS) hds hl
    simp only [trQDt, trQDt_qapps] at hsb ⊢
    refine hsb.trans (SemEq.of_star ?_ |>.trans (SemEq.refl _))
    rw [qapps_subst]
    simp only [QDict.subst, List.map_map, trQDt_qapps, trQDt]
    have e : (List.range ts.length).map
          (trQDt N id ∘ (fun x => QDict.subst (argsQ ds) x) ∘ fun k => (QDict.var k).slot i) =
        ds.map (trQDt N id ∘ fun x => x.slot i) := by
      apply List.ext_getElem (by simp [hl])
      intro k h₁ h₂
      simp only [List.getElem_map, List.getElem_range, Function.comp, QDict.subst, argsQ]
      rw [getD_lt (by simpa [hl] using h₁)]
    rw [e]; exact .refl
  | strctSub hC hf => exact glob_sem (hR.strctSub hC hf).symm
  | strctLe hC h1 h2 hs => exact glob_sem (hR.strctLe hC h1 h2 hs)
  | primSub hq hp => exact glob_sem (hR.primSub hq hp).symm

/-- **End-to-end operational diamond equivalence in λFlick⁺**:
under `QCoherent` and `QRealRun`, any two quantified diamond derivations evaluate in λFlick⁺
to the exact same dictionary value after any valid closing `(θ, ρ)`. -/
theorem qdiamond_eval_eq {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
    {clsLt instLt : Nat → Nat → Prop}
    (h : QCoherent P lt slotLt clsLt instLt) (hR : QRealRun P N root)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {Q : Cn}
    {p₁ p₂ : QPath} {qs₁ qs₂ : QSpec} {ts₁ ts₂ : Nat → Ty} {es₁ es₂ : List QDict}
    (hcq₁ : QCloQ P Δ p₁ qs₁) (hs₁ : QServes P Q (qs₁.instHead ts₁))
    (he₁ : QEnt P Δ (qs₁.instPremises ts₁) es₁)
    (hcq₂ : QCloQ P Δ p₂ qs₂) (hs₂ : QServes P Q (qs₂.instHead ts₂))
    (he₂ : QEnt P Δ (qs₂.instPremises ts₂) es₂) :
    SemEq root (trQDt N id ((p₁.eval es₁).subst ρ)) (trQDt N id ((p₂.eval es₂).subst ρ)) :=
  qeqv_sem hR (qdiamond_equiv h hρ hcq₁ hs₁ he₁ hcq₂ hs₂ he₂)

end Flick.Elab
