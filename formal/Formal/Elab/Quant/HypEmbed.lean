import Formal.Elab.Quant.Hyp

/-!
# Conservative embedding of plain `Coherent` into `QCoherent`
-/

namespace Flick.Elab

/-! ### Conservative embedding of plain `Coherent` into `QCoherent` -/

theorem clo_toQCloBound {P : Prog} {lt : Cn → Cn → Prop} (h : Coherent P lt)
    {I : Nat} {ins : Inst} {σ : Nat → Ty} {Q : Cn}
    (hI : P.insts I = some ins) (hserv : Cn.Serves P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩)
    {d : Dict} {Q' : Cn} (hc : Clo P ins.ctx d Q') :
    QCloBound P.toQProg (fun p => lt p.1 Q) ins.ctx σ d.toQDict Q' ∧ lt (Q'.subst σ) Q := by
  induction hc with
  | given hk =>
    exact ⟨.given hk, h.k5inst hI (List.mem_of_getElem? hk) hserv⟩
  | super _ hs ih =>
    have hlt := h.lt_trans (h.k5super (Prog.super_subst σ hs)) ih.2
    exact ⟨.super ih.1 (by rw [Prog.toQProg_plainSuper]; exact hs) ih.2, hlt⟩

theorem ent_toQEntBound {P : Prog} {lt : Cn → Cn → Prop} (h : Coherent P lt)
    {I : Nat} {ins : Inst} {σ : Nat → Ty} {Q : Cn}
    (hI : P.insts I = some ins) (hserv : Cn.Serves P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩)
    {qs : List Cn} {ds : List Dict} (he : Ent P ins.ctx qs ds) :
    QEntBound P.toQProg (fun p => lt p.1 Q) ins.ctx σ qs (ds.map Dict.toQDict) := by
  induction he with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc => exact .given (clo_toQCloBound h hI hserv hc).1 (.refl _)
  | prim h1 h2 => exact .prim h1 h2
  | strct h1 h2 _ ih =>
    simpa [Dict.toQDict_apps, Dict.toQDict] using QEntBound.strct (P := P.toQProg) h1 h2 ih
  | @inst Q' J ins' σ' ds' h1 h2 _ ih =>
    have hI' : P.toQProg.insts J = some ins'.toQInst := by simp [Prog.toQProg, h1]
    simpa [Dict.toQDict_apps, Dict.toQDict, Inst.toQInst] using QEntBound.inst hI' h2 ih

/-- **Conservative embedding**: every plain `Coherent P lt` (with acyclic class and instance-slot
graphs) embeds into `QCoherent P.toQProg` using `slotLt p q := lt p.1 q.1`. -/
theorem Coherent.toQCoherent {P : Prog} {lt : Cn → Cn → Prop} {clsLt instLt : Nat → Nat → Prop}
    (h : Coherent P lt)
    (hcls_wf : WellFounded clsLt)
    (hcls_sup : ∀ {C i : Nat} {S : Cn}, (P.supers C)[i]? = some S → clsLt S.cls C)
    (hinst_wf : WellFounded instLt)
    (hinst_acyc : ∀ {I : Nat} {ins : Inst} {i : Nat} {s : Dict} {J : Nat},
      P.insts I = some ins → ins.slots[i]? = some s → s.toQDict.UsesInst J → instLt J I) :
    QCoherent P.toQProg lt (fun p q => lt p.1 q.1) clsLt instLt where
  k1' hI hJ hs1 hs2 := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI hJ
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    obtain ⟨jns₀, hJ₀, rfl⟩ := hJ
    exact h.k1' hI₀ hJ₀ hs1 hs2
  super_serves hs h1 h2 := by
    rw [Prog.toQProg_plainSuper] at h1 h2
    exact h.super_serves hs h1 h2
  qsuper_serves _ h1 _ := by rw [Prog.toQProg_quantSuper] at h1; cases h1
  lt_wf := h.lt_wf
  lt_trans := h.lt_trans
  k5inst hI hc hs := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    exact h.k5inst hI₀ hc hs
  k5mono hI hs1 hs2 c hc := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    exact h.k5mono hI₀ hs1 hs2 c hc
  k5super hs := by rw [Prog.toQProg_plainSuper] at hs; exact h.k5super hs
  k5fields := h.k5fields
  k5qprem hq _ := by rw [Prog.toQProg_quantSuper] at hq; cases hq
  clsLt_wf := hcls_wf
  cls_plainSuper hs := by
    simp only [Prog.toQProg, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨S₀, hS₀, heq⟩ := hs
    cases heq
    exact hcls_sup hS₀
  cls_quantSuper hs := by
    simp only [Prog.toQProg, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨_, _, heq⟩ := hs; cases heq
  instLt_wf := hinst_wf
  inst_slot_acyclic hI hsl huse := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    simp only [Inst.toQInst, List.getElem?_map, Option.map_eq_some_iff] at hsl
    obtain ⟨s₀, hs₀, rfl⟩ := hsl
    exact hinst_acyc hI₀ hs₀ huse
  slotLt_wf := InvImage.wf Prod.fst h.lt_wf
  slot_fields hC hf ht _ := h.k5fields hC hf ht
  k6prim hp hI := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    exact h.k6prim hp hI₀
  k6struct hC hf hI hs1 hs2 := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    exact h.k6struct hC hf hI₀ hs1 hs2
  primStruct := h.primStruct
  primSupers hp := by simp [Prog.toQProg, h.primSupers hp]
  primVar := h.primVar
  structSupers hC hs := by
    simp only [Prog.toQProg, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨S₀, hS₀, heq⟩ := hs; cases heq
    exact h.structSupers hC hS₀
  structNoQuant _ hs := by
    simp only [Prog.toQProg, List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨_, _, heq⟩ := hs; cases heq
  fields_serves := h.fields_serves
  fields_sub := h.fields_sub
  k7_plain hI hsup := by
    simp only [Prog.toQProg, Option.map_eq_some_iff] at hI
    obtain ⟨ins₀, hI₀, rfl⟩ := hI
    rw [Prog.toQProg_plainSuper] at hsup
    obtain ⟨s, hsl, hse⟩ := h.k7 hI₀ hsup
    refine ⟨s.toQDict, by simp [Inst.toQInst, hsl], fun hserv _ => ?_⟩
    simpa [Inst.toQInst] using ent_toQEntBound h hI₀ hserv hse
  k7_quant _ hq := by rw [Prog.toQProg_quantSuper] at hq; cases hq
  fields_subst := h.fields_subst
  prims_subst := h.prims_subst

end Flick.Elab
