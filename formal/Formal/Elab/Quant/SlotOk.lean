import Formal.Elab.Quant.CoherenceBase

/-!
# Quantified superclass coherence: `qslot_ok`, non-circularity, strict rejection, diamond equivalence, and `T6b_quant`

Main theorems:
- `qslot_ok`: every plain and quantified superclass slot of a closed dictionary is `QEqv` to a
  closed derivation of the target constraint (proved by well-founded induction on `slotLt`).
- Non-circularity under `QCoherent`:
  - `no_cyclic_superclass`: no class reaches itself via plain/quantified superclasses (`FLICK-C008`);
  - `no_self_quant_premise`: no quantified superclass has its own head as premise (`FLICK-C007`);
  - `no_circular_instance_slots`: no instance depends on itself directly or transitively via
    superclass slot bodies (`self_cycle` / `mutual_inst`, `FLICK-C008`).
- Strict overlap rejection (no arbitrary tie-breaker):
  - `StrictQEnt.toQEnt`
  - `strict_rejects_distinct_quant_overlap`
  - `strict_rejects_quant_global_overlap`
  - `strict_rejects_quant_struct_overlap`
- Coherence and `T6b` extensions:
  - `qlemma_6_1`, `qlemma_6_1_strict`: any two derivations of `Q` under `Δ` agree up to `QEqv`
    under any valid closing `(θ, ρ)` (including dynamic givens);
  - `qlemma_6_2`: ground cache soundness under quantified givens;
  - `qdiamond_equiv`, `qdiamond_equiv_strict`: diamond equivalence for two quantified closure
    paths (e.g. `LeftTrans`/`RightTrans` from `BothTrans`);
  - `T6b_quant`, `T6b_quant_strict`: conservative quantified extensions of `T6b`.
-/

namespace Flick.Elab

variable {P : QProg} {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
  {clsLt instLt : Nat → Nat → Prop}

/-! ### Slot correctness for plain and quantified superclasses (`qslot_ok`) -/

/-- **Plain and quantified slot soundness**: for every `(Q, Target)`, projecting a plain
superclass slot `Q → Target` or projecting a quantified superclass slot `Q → ∀ᾱ. P̄ ⇒ H`
and applying closed premise derivations `es` (with `H[ts] = Target`) yields a `QEqv`-equivalent
closed derivation of `Target`. -/
theorem qslot_ok (h : QCoherent P lt slotLt clsLt instLt) (p : Cn × Cn) : SlotOKAt P p := by
  induction p using h.slotLt_wf.induction with
  | _ p ih =>
    rcases p with ⟨Q, Target⟩
    constructor
    · -- Part 1: PlainSlotOKAt P Q Target
      intro d₀ i hd hs
      rcases hd.single with ⟨_, hc, _⟩ | ⟨_, _, _, _, hcq, _, _, _⟩ |
          ⟨pr, hp, -, rfl⟩ | ⟨C, τ, ts, ds, rfl, hC, hf, hds, rfl⟩ |
          ⟨I, ins, σ, ds, hI, hserv, hds, rfl⟩
      · exact hc.not_nil.elim
      · exact hcq.not_nil.elim
      · simp [QProg.plainSuper, h.primSupers hp] at hs
      · unfold QProg.plainSuper at hs
        cases hS₀ : (P.supers C)[i]? with
        | none => rw [hS₀] at hs; cases hs
        | some sd =>
          cases sd with
          | quant _ => rw [hS₀] at hs; cases hs
          | plain S₀ =>
            rw [hS₀] at hs
            simp only [Option.some.injEq] at hs
            subst hs
            obtain ⟨hSC, hSa⟩ := h.structSupers hC hS₀
            have hTarget : S₀.subst (params [τ]) = ⟨S₀.cls, [τ]⟩ := by
              simp [Cn.subst, hSa, Ty.subst, params]
            have key : ∀ (us : List Ty) (es : List QDict), (∀ t ∈ us, t ∈ ts) →
                QEnt P [] (us.map fun t => ⟨C, [t]⟩) es →
                ∃ es', QEnt P [] (us.map fun t => ⟨S₀.cls, [t]⟩) es' ∧
                  All2 (QEqv P) (es.map (.slot · i)) es' := by
              intro us
              induction us with
              | nil => intro es _ he; cases he; exact ⟨[], .nil, .nil⟩
              | cons u us ihu =>
                intro es hsub he
                obtain ⟨e, es₀, rfl, he₁, he₂⟩ := he.uncons
                have hsup : P.plainSuper ⟨C, [u]⟩ i = some ⟨S₀.cls, [u]⟩ := by
                  simp [QProg.plainSuper, hS₀, Cn.subst, hSa, Ty.subst, params]
                have hlt : slotLt (⟨C, [u]⟩, ⟨S₀.cls, [u]⟩) (⟨C, [τ]⟩, S₀.subst (params [τ])) := by
                  rw [hTarget]
                  exact h.slot_fields hC hf (hsub u List.mem_cons_self) hS₀
                obtain ⟨e', r, he'⟩ := (ih _ hlt).1 e i he₁ hsup
                obtain ⟨es', h₂, a⟩ := ihu es₀ (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) he₂
                exact ⟨e' :: es', .cons he' h₂, .cons r a⟩
            obtain ⟨es', he', a⟩ := key ts ds (fun _ ht => ht) hds
            refine ⟨qapps (.strct S₀.cls τ) es',
              .trans (.strctSlot hC hS₀ hf hds) (QEqv.apps .refl a), ?_⟩
            rw [hTarget]
            exact .strct hSC hf he'
      · have hcls : ins.cls = Q.cls := hserv.1
        unfold QProg.plainSuper at hs
        cases hS₀ : (P.supers Q.cls)[i]? with
        | none => rw [hS₀] at hs; cases hs
        | some sd =>
          cases sd with
          | quant _ => rw [hS₀] at hs; cases hs
          | plain S₀ =>
            have hsupQ : P.plainSuper Q i = some Target := by unfold QProg.plainSuper; exact hs
            have hsupIns : P.plainSuper ⟨ins.cls, ins.head⟩ i = some (S₀.subst (params ins.head)) := by
              simp [QProg.plainSuper, hcls, hS₀]
            obtain ⟨s, hsl, hse⟩ := h.k7_plain hI hsupIns
            have hbound : QEntBound P (SlotOKAt P) ins.ctx σ [S₀.subst (params ins.head)] [s] :=
              (hse hserv hsupQ).mono fun p' hp' => ih p' hp'
            have hρ : QCloses P ins.ctx σ (argsQ ds) := fun k c hk =>
              hds.get.2 k _ (by simp [hk])
            obtain ⟨ds', e, a⟩ := qclosed_rep h hρ hbound
            obtain ⟨d', rfl, r⟩ := a.qsingle
            have hsupH : P.plainSuper ⟨ins.cls, ins.head.map (·.subst σ)⟩ i =
                some ((S₀.subst (params ins.head)).subst σ) :=
              QProg.plainSuper_subst σ hsupIns
            have hSS : QServes P Target ((S₀.subst (params ins.head)).subst σ) :=
              h.super_serves hserv hsupQ hsupH
            obtain ⟨d'', r', hd''⟩ := qent_serves h _ (by simpa using e) hSS
            have hsPlain : s.Plain := hbound.toQEnt.plain s List.mem_cons_self
            exact ⟨d'', .trans (.instSlot hI hsl hsPlain hds) (.trans r r'), hd''⟩
    · -- Part 2: QuantSlotOKAt P Q Target
      intro d₀ i qs ts es hd hq hhead hes
      rcases hd.single with ⟨_, hc, _⟩ | ⟨_, _, _, _, hcq, _, _, _⟩ |
          ⟨pr, hp, -, rfl⟩ | ⟨C, τ, ts_f, ds, rfl, hC, hf, hds, rfl⟩ |
          ⟨I, ins, σ, ds, hI, hserv, hds, rfl⟩
      · exact hc.not_nil.elim
      · exact hcq.not_nil.elim
      · simp [QProg.quantSuper, h.primSupers hp] at hq
      · unfold QProg.quantSuper at hq
        cases hq₀ : (P.supers C)[i]? with
        | none => rw [hq₀] at hq; cases hq
        | some sd =>
          cases sd with
          | plain _ => rw [hq₀] at hq; cases hq
          | quant qs₀ => exact (h.structNoQuant hC hq₀).elim
      · have hcls : ins.cls = Q.cls := hserv.1
        unfold QProg.quantSuper at hq
        cases hq₀ : (P.supers Q.cls)[i]? with
        | none => rw [hq₀] at hq; cases hq
        | some sd =>
          cases sd with
          | plain _ => rw [hq₀] at hq; cases hq
          | quant qs₀ =>
            have hqQ : P.quantSuper Q i = some qs := by unfold QProg.quantSuper; exact hq
            have hqIns : P.quantSuper ⟨ins.cls, ins.head⟩ i = some (qs₀.subst (params ins.head)) := by
              simp [QProg.quantSuper, hcls, hq₀]
            let qs_ins := qs₀.subst (params ins.head)
            have hqH : P.quantSuper ⟨ins.cls, ins.head.map (·.subst σ)⟩ i = some (qs_ins.subst σ) :=
              QProg.quantSuper_subst σ hqIns
            obtain ⟨hk_eq, hplen_eq, hprem_serv, hhead_serv⟩ :=
              h.qsuper_serves hserv hqQ hqH (ts := ts)
            -- Transport caller's premise derivations `es` along contravariant `hprem_serv`
            obtain ⟨es', hes_eqv, hes'⟩ := qent_serves_all h hprem_serv hes
            -- Obtain the quantified slot body `lam |P̄| s` from `k7_quant`
            obtain ⟨s, hsl, hse⟩ := h.k7_quant hI hqIns
            have hbound : QEntBound P (SlotOKAt P)
                (qs_ins.premises ++ ins.ctx.map (Cn.ren (· + qs_ins.k)))
                (quantSubst qs_ins.k ts σ) [qs_ins.head] [s] :=
              (hse hserv hqQ).mono fun p' hp' =>
                ih p' (by dsimp only at hhead hp'; rwa [hhead] at hp')
            -- Length of `es'` matches `qs_ins.premises.length`
            have hes'_len : es'.length = qs_ins.premises.length := by
              have h1 := hes'.get.1
              simp only [QSpec.instPremises, QSpec.subst, List.length_map] at h1
              exact h1
            -- Show `appendD es' (argsQ ds)` closes `qs_ins.premises ++ ins.ctx↑` at `quantSubst`
            have hρ : QCloses P (qs_ins.premises ++ ins.ctx.map (Cn.ren (· + qs_ins.k)))
                (quantSubst qs_ins.k ts σ) (appendD es' (argsQ ds)) := by
              intro m c hm
              by_cases hlt : m < qs_ins.premises.length
              · rw [List.getElem?_append_left hlt] at hm
                have hm' : m < es'.length := by omega
                simp only [appendD, hm', ↓reduceDIte]
                have hget : ((qs_ins.subst σ).instPremises ts)[m]? =
                    some (c.subst (quantSubst qs_ins.k ts σ)) := by
                  simp only [QSpec.instPremises, QSpec.subst, List.getElem?_map, hm, Option.map_some,
                    Option.some.injEq]
                  exact (Cn.subst_quantSubst c qs_ins.k ts σ).symm
                have hres := hes'.get.2 m _ hget
                simp only [argsQ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm',
                  Option.getD_some] at hres
                exact hres
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hm
                have hge : ¬ m < es'.length := by omega
                simp only [appendD, hge, ↓reduceDIte]
                rw [List.getElem?_map] at hm
                cases hc₀ : ins.ctx[m - qs_ins.premises.length]? with
                | none => rw [hc₀] at hm; cases hm
                | some c₀ =>
                  rw [hc₀] at hm
                  simp only [Option.map_some, Option.some.injEq] at hm
                  subst hm
                  rw [Cn.ren_add_quantSubst]
                  have hget : (ins.ctx.map (·.subst σ))[m - qs_ins.premises.length]? =
                      some (c₀.subst σ) := by
                    simp [hc₀]
                  have hres := hds.get.2 (m - qs_ins.premises.length) _ hget
                  simpa [hes'_len] using hres
            -- Apply `qclosed_rep` to `s`
            obtain ⟨ds', he_s, ha_s⟩ := qclosed_rep h hρ hbound
            obtain ⟨d', rfl, r_s⟩ := ha_s.qsingle
            have hhead_sub : qs_ins.head.subst (quantSubst qs_ins.k ts σ) =
                (qs_ins.subst σ).instHead ts :=
              Cn.subst_quantSubst qs_ins.head qs_ins.k ts σ
            rw [List.map_cons, List.map_nil, hhead_sub] at he_s
            -- Transport from `(qs_ins.subst σ).instHead ts` to `Target = qs.instHead ts`
            obtain ⟨d'', r_tr, hd''⟩ := qent_serves h _ he_s (hhead ▸ hhead_serv)
            -- Chain: `qapps (.slot (I ds) i) es ≈ qapps (.slot (I ds) i) es' ≈ s[es', ds] ≈ d' ≈ d''`
            have h_step1 : QEqv P (qapps (.slot (qapps (.inst I) ds) i) es)
                (qapps (.slot (qapps (.inst I) ds) i) es') :=
              QEqv.apps .refl hes_eqv
            have hsPlain : s.Plain := hbound.toQEnt.plain s List.mem_cons_self
            have h_step2 : QEqv P (qapps (.slot (qapps (.inst I) ds) i) es')
                (s.subst (appendD es' (argsQ ds))) :=
              QEqv.quantInstSlot hI hsl hsPlain hds hes'_len hes'
            exact ⟨d'', .trans h_step1 (.trans h_step2 (.trans r_s r_tr)), hd''⟩


end Flick.Elab
