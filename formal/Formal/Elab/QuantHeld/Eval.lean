import Formal.Elab.QuantHeld.Hyp

/-!
# Held quantified constraints: evaluation and subject reduction

`Ev P x h`: the dictionary `x` evaluates to the head form `h`, an instance, structural or
primitive dictionary applied to its (unevaluated) arguments. Slots of instance dictionaries
unfold to the instance's slot bodies, slots of structural dictionaries to the structural
dictionary of the superclass, and lambdas reduce on their arguments: the steps of `QRed`, here on
any values.

`Evaluates P` is the one assumption about evaluation the coherence theorems take: every plain
value evaluates to a head form. The checker's superclass and slot acyclicity (`FLICK-C008`) and
the Paterson conditions on contexts are meant to ensure it; that is not mechanized here.

`Ev.sv` (subject reduction): a plain value evaluates to a plain value of the same constraint.
-/

namespace Flick.Elab

/-- Big-step evaluation of a dictionary to a head form. -/
inductive Ev (P : HProg) : QDict → QDict → Prop
  | inst {I : Nat} {ds : List QDict} : Ev P (qapps (.inst I) ds) (qapps (.inst I) ds)
  | strct {C : Nat} {τ : Ty} {ds : List QDict} :
      Ev P (qapps (.strct C τ) ds) (qapps (.strct C τ) ds)
  | prim {p : Nat} {q : Cn} : Ev P (.prim p q) (.prim p q)
  | slotI {y : QDict} {i I : Nat} {ins : HInst} {ds : List QDict} {s h : QDict} :
      Ev P y (qapps (.inst I) ds) → P.insts I = some ins → ins.slots[i]? = some s →
      Ev P (s.subst (argsQ ds)) h → Ev P (.slot y i) h
  | slotS {y : QDict} {i C : Nat} {τ : Ty} {ds : List QDict} {S : Cn} :
      Ev P y (qapps (.strct C τ) ds) → (P.base.supers C)[i]? = some (.plain S) →
      Ev P (.slot y i) (qapps (.strct S.cls τ) (ds.map (.slot · i)))
  | appLam {n : Nat} {b : QDict} {es : List QDict} {h : QDict} : es.length = n →
      Ev P (b.subst (dinst es)) h → Ev P (qapps (.lam n b) es) h
  | appSlot {y : QDict} {i I : Nat} {ins : HInst} {ds : List QDict} {n : Nat} {s : QDict}
      {es : List QDict} {h : QDict} :
      Ev P y (qapps (.inst I) ds) → P.insts I = some ins → ins.slots[i]? = some (.lam n s) →
      es.length = n → Ev P ((s.subst (liftD n (argsQ ds))).subst (dinst es)) h →
      Ev P (qapps (.slot y i) es) h

/-- **The evaluation hypothesis**: every plain dictionary value evaluates to a head form. -/
def Evaluates (P : HProg) : Prop :=
  ∀ (c : Cn) (x : QDict), SV P (.plain c) x → ∃ h, Ev P x h

/-- Head forms. -/
def IsHead (h : QDict) : Prop :=
  (∃ I ds, h = qapps (.inst I) ds) ∨ (∃ C τ ds, h = qapps (.strct C τ) ds) ∨
    (∃ p q, h = .prim p q)

theorem Ev.isHead {P : HProg} {x h : QDict} (e : Ev P x h) : IsHead h := by
  induction e with
  | inst => exact .inl ⟨_, _, rfl⟩
  | strct => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | prim => exact .inr (.inr ⟨_, _, rfl⟩)
  | slotI _ _ _ _ _ ih => exact ih
  | slotS => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | appLam _ _ ih => exact ih
  | appSlot _ _ _ _ _ _ ih => exact ih

variable {P : HProg}

theorem plainSuper_decl {Q S : Cn} {i : Nat} (h : P.base.plainSuper Q i = some S) :
    ∃ S₀, (P.base.supers Q.cls)[i]? = some (.plain S₀) ∧ S = S₀.subst (params Q.args) := by
  unfold QProg.plainSuper at h
  split at h
  · rename_i S₀ hs; cases h; exact ⟨S₀, hs, rfl⟩
  · cases h

theorem quantSuper_decl {Q : Cn} {i : Nat} {qs : QSpec} (h : P.base.quantSuper Q i = some qs) :
    ∃ qs₀, (P.base.supers Q.cls)[i]? = some (.quant qs₀) ∧ qs = qs₀.subst (params Q.args) := by
  unfold QProg.quantSuper at h
  split at h
  · rename_i qs₀ hs; cases h; exact ⟨qs₀, hs, rfl⟩
  · cases h

theorem SVs.serves_all2 {as bs : List Cn} {es : List QDict}
    (h : All2 (fun pQ pH => HServes P pH pQ) as bs) (hes : SVs P (as.map .plain) es) :
    SVs P (bs.map .plain) es := by
  induction h generalizing es with
  | nil => exact hes
  | cons hab _ ih =>
    cases es with
    | nil => exact absurd hes.1 (by simp)
    | cons e es => exact .cons (hes.head.serves hab) (ih hes.tail)

/-- A plain superclass slot of an instance value is a value of the superclass. -/
theorem slot_plain_sv (hC : HCoherent P) {Q S c : Cn} {I i : Nat} {ins : HInst}
    {ds : List QDict} {s : QDict} (hy : SV P (.plain Q) (qapps (.inst I) ds))
    (hS : P.base.plainSuper Q i = some S) (hcS : HServes P c S) (hI : P.insts I = some ins)
    (hs : ins.slots[i]? = some s) : SV P (.plain c) (s.subst (argsQ ds)) := by
  obtain ⟨ins', σ, hI', hQ, hds⟩ := hy.inv_inst
  rw [hI] at hI'; cases hI'
  obtain ⟨S₀, hsup, hSeq⟩ := plainSuper_decl hS
  have hcls : ins.cls = Q.cls := hQ.1
  have hsupI : P.base.plainSuper ⟨ins.cls, ins.head⟩ i =
      some (S₀.subst (params ins.head)) := by
    simp [QProg.plainSuper, hcls, hsup]
  obtain ⟨s', hs', hb⟩ := hC.plain_slot hI hsupI
  rw [hs] at hs'; cases hs'
  have hv := (hb.sv hds.close_inst).head
  have hsupσ := QProg.plainSuper_subst σ hsupI
  have hss := hC.super_serves hQ hS hsupσ
  exact hv.serves (hcS.trans hss)

/-- A quantified superclass slot of an instance value, applied to values for its premises, is a
value of its head. -/
theorem slot_quant_sv (hC : HCoherent P) {Q c : Cn} {qsQ : QSpec} {I i : Nat} {ins : HInst}
    {ds : List QDict} {n : Nat} {s : QDict} {ts : Nat → Ty} {es : List QDict}
    (hy : SV P (.plain Q) (qapps (.inst I) ds)) (hq : P.base.quantSuper Q i = some qsQ)
    (hes : SVs P (qsQ.toQ2.instPrems ts) es) (hc : HServes P c (qsQ.toQ2.instHead ts))
    (hI : P.insts I = some ins) (hs : ins.slots[i]? = some (.lam n s)) :
    SV P (.plain c) (qapps ((QDict.lam n s).subst (argsQ ds)) es) := by
  obtain ⟨ins', σ, hI', hQ, hds⟩ := hy.inv_inst
  rw [hI] at hI'; cases hI'
  obtain ⟨qs₀, hsup, hqeq⟩ := quantSuper_decl hq
  have hcls : ins.cls = Q.cls := hQ.1
  have hsupI : P.base.quantSuper ⟨ins.cls, ins.head⟩ i =
      some (qs₀.subst (params ins.head)) := by
    simp [QProg.quantSuper, hcls, hsup]
  obtain ⟨s', hs', hb⟩ := hC.quant_slot hI hsupI
  rw [hs] at hs'; cases hs'
  have hlam := SV.lam (θ := σ) (ρ := argsQ ds) hb hds.close_inst
  have hlen : (qs₀.subst (params ins.head)).toQ2.prems.length =
      (qs₀.subst (params ins.head)).premises.length := by simp [QSpec.toQ2]
  rw [hlen, ← QSpec.toQ2_subst] at hlam
  have hsupσ := QProg.quantSuper_subst σ hsupI
  obtain ⟨hprem, hhead⟩ := hC.qsuper_serves (ts := ts) hQ hq hsupσ
  refine .app' hlam ?_ (hc.trans hhead)
  rw [QSpec.toQ2_instPrems] at hes ⊢
  exact hes.serves_all2 hprem

/-- **Subject reduction**: a plain value evaluates to a plain value of the same constraint. -/
theorem Ev.sv (hC : HCoherent P) {x h : QDict} (e : Ev P x h) :
    ∀ {c : Cn}, SV P (.plain c) x → SV P (.plain c) h := by
  induction e with
  | inst => exact id
  | strct => exact id
  | prim => exact id
  | @slotI y i I ins ds s h ey hI hs _ ih₁ ih₂ =>
    intro c hx
    rcases SV.inv_slotApp (es := []) hx with ⟨-, Q, S, hy, hS, hcS⟩ | ⟨Q, qsQ, ts, hy, hq, hes, hc⟩
    · exact ih₂ (slot_plain_sv hC (ih₁ hy) hS hcS hI hs)
    · obtain ⟨ins', σ, hI', hQ, _⟩ := (ih₁ hy).inv_inst
      rw [hI] at hI'; cases hI'
      obtain ⟨qs₀, hsup, -⟩ := quantSuper_decl hq
      have hsupI : P.base.quantSuper ⟨ins.cls, ins.head⟩ i =
          some (qs₀.subst (params ins.head)) := by
        simp [QProg.quantSuper, show ins.cls = Q.cls from hQ.1, hsup]
      obtain ⟨s', hs', -⟩ := hC.quant_slot hI hsupI
      rw [hs] at hs'; cases hs'
      exact ih₂ (slot_quant_sv hC (ih₁ hy) hq hes hc hI hs)
  | @slotS y i C τ ds S ey hS ih =>
    intro c hx
    rcases SV.inv_slotApp (es := []) hx with ⟨-, Q, S', hy, hS', hcS⟩ | ⟨Q, qsQ, ts, hy, hq, -, -⟩
    · obtain ⟨θ, ts, hC', hf, hQ, hds⟩ := (ih hy).inv_strct
      obtain ⟨hSC, hSargs⟩ := hC.structSupers hC' hS
      have hcls : C = Q.cls := hQ.1
      have hsupT : ∀ t : Ty, P.base.plainSuper ⟨C, [t]⟩ i = some ⟨S.cls, [t]⟩ := by
        intro t
        obtain ⟨cl, args⟩ := S
        simp only at hSargs hSC
        subst hSargs
        simp [QProg.plainSuper, hS, Cn.subst, Ty.subst, params]
      have hss := hC.super_serves hQ hS' (hsupT _)
      refine .strct' hSC hf (hcS.trans hss) ⟨by simpa using hds.1, fun j F d hF hd => ?_⟩
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hF hd
      obtain ⟨t, ht, rfl⟩ := hF
      obtain ⟨d', hd', rfl⟩ := hd
      have hv : SV P (.plain ⟨C, [t.subst θ]⟩) d' := hds.get (k := j) (by simp [ht]) hd'
      exact .slot hv (hsupT _) (Cn.Serves.refl _)
    · obtain ⟨θ, ts, -, -, hQ, -⟩ := (ih hy).inv_strct
      obtain ⟨qs₀, hsup, -⟩ := quantSuper_decl hq
      rw [← show C = Q.cls from hQ.1, hS] at hsup
      cases hsup
  | appLam _ _ ih =>
    intro c hx
    exact ih hx.beta_plain
  | @appSlot y i I ins ds n s es h ey hI hs hl _ ih₁ ih₂ =>
    intro c hx
    rcases hx.inv_slotApp with ⟨rfl, Q, S, hy, hS, hcS⟩ | ⟨Q, qsQ, ts, hy, hq, hes, hc⟩
    · have hv := slot_plain_sv hC (ih₁ hy) hS hcS hI hs
      exact ih₂ (SV.beta_plain (es := []) hv)
    · exact ih₂ (slot_quant_sv hC (ih₁ hy) hq hes hc hI hs).beta_plain

end Flick.Elab
