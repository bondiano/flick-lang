import Formal.Elab.Quant.EntServes

/-!
# Transitive closure soundness (`qclo_rep`, `qcloQ_rep`) and closed uniqueness (`qclosed_unique_common`)
-/

namespace Flick.Elab

variable {P : QProg} {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
  {clsLt instLt : Nat → Nat → Prop}

/-! ### Transitive closure soundness (`qclo_rep`, `qcloQ_rep`) and closing (`qclosed_rep`) -/

/-- Atomic transitive closure soundness: after closing `(θ, ρ)`, every `QCloBound` derivation
is `QEqv`-equivalent to a closed derivation of `Q.subst θ`. -/
theorem qclo_rep {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {d : QDict} {Q : Cn}
    (hc : QCloBound P (SlotOKAt P) Δ θ d Q) :
    ∃ d', QEqv P (d.subst ρ) d' ∧ QEnt P [] [Q.subst θ] [d'] := by
  induction hc with
  | given hk => exact ⟨_, .refl, hρ _ _ hk⟩
  | super _ hs hok ih =>
    obtain ⟨d₀, he, hd₀⟩ := ih
    obtain ⟨d', h1, h2⟩ := hok.1 d₀ _ hd₀ (QProg.plainSuper_subst θ hs)
    exact ⟨d', .trans (.slot he) h1, h2⟩

/-- **Quantified transitive closure soundness**: covers plain-to-quantified (`ofPlain`),
quantified-to-plain (`plainSuper`), and quantified-to-quantified (`quantSuper`) paths.
Given closed premise derivations `es` for `(qs.instPremises ts).map (·.subst θ)`, evaluating
`(p.subst ρ).eval es` yields a `QEqv`-equivalent closed derivation of `(qs.instHead ts).subst θ`. -/
theorem qcloQ_rep {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {p : QPath} {qs : QSpec} {ts : Nat → Ty}
    (hcq : QCloQBound P (SlotOKAt P) Δ θ p qs ts) :
    ∀ {es : List QDict},
      QEnt P [] ((qs.instPremises ts).map (·.subst θ)) es →
      ∃ d', QEqv P ((p.subst ρ).eval es) d' ∧ QEnt P [] [(qs.instHead ts).subst θ] [d'] := by
  induction hcq with
  | @ofPlain d Q i qs ts hc hq hok =>
    intro es hes
    obtain ⟨d₀, he, hd₀⟩ := qclo_rep hρ hc
    have hqθ : P.quantSuper (Q.subst θ) i = some (qs.subst θ) :=
      QProg.quantSuper_subst θ hq
    let ts' : Nat → Ty := fun j => (ts j).subst θ
    have hprem : (qs.subst θ).instPremises ts' = (qs.instPremises ts).map (·.subst θ) :=
      QSpec.instPremises_subst qs ts θ
    have hhead : (qs.subst θ).instHead ts' = (qs.instHead ts).subst θ :=
      QSpec.instHead_subst qs ts θ
    obtain ⟨d', h1, h2⟩ := hok.2 d₀ i (qs.subst θ) ts' es hd₀ hqθ hhead (hprem ▸ hes)
    exact ⟨d', .trans (QEqv.apps_left (.slot he) es) h1, h2⟩
  | @plainSuper p qs i S ts hcq hs hok ih =>
    intro es hes
    obtain ⟨d₀, he, hd₀⟩ := ih hes
    have hs₁ : P.plainSuper (qs.instHead ts) i = some (S.subst (instQ qs.k ts)) :=
      QProg.plainSuper_subst (instQ qs.k ts) hs
    have hs₂ : P.plainSuper ((qs.instHead ts).subst θ) i =
        some ((S.subst (instQ qs.k ts)).subst θ) :=
      QProg.plainSuper_subst θ hs₁
    obtain ⟨d', h1, h2⟩ := hok.1 d₀ i hd₀ hs₂
    exact ⟨d', .trans (.slot he) h1, h2⟩
  | @quantSuper p qs₁ i qs₂ ts hcq hq hok ih =>
    intro es hes
    have hcomp := QSpec.compose_instPremises qs₁ qs₂ ts
    rw [hcomp, List.map_append] at hes
    obtain ⟨hes₁, hes₂⟩ := QEnt.split_append hes
    have hlen₁ : ((qs₁.instPremises (composeOuterTs qs₂.k ts)).map (·.subst θ)).length =
        qs₁.premises.length := by
      simp [QSpec.instPremises]
    rw [hlen₁] at hes₁ hes₂
    obtain ⟨d₀, he, hd₀⟩ := ih hes₁
    obtain ⟨qs₂', hq₂', hk₂', hprem₂', hhead₂'⟩ := QSpec.compose_quantSuper_inst hq ts
    have hq₂θ : P.quantSuper ((qs₁.instHead (composeOuterTs qs₂.k ts)).subst θ) i =
        some (qs₂'.subst θ) :=
      QProg.quantSuper_subst θ hq₂'
    let ts' : Nat → Ty := fun j => (ts j).subst θ
    have hprem_eq : (qs₂'.subst θ).instPremises ts' =
        (qs₂.premises.map (·.subst (instQ (qs₂.k + qs₁.k) ts))).map (·.subst θ) := by
      rw [QSpec.instPremises_subst, hprem₂']
    have hhead_eq : (qs₂'.subst θ).instHead ts' =
        (qs₂.head.subst (instQ (qs₂.k + qs₁.k) ts)).subst θ := by
      rw [QSpec.instHead_subst, hhead₂']
    obtain ⟨d', h1, h2⟩ :=
      hok.2 d₀ i (qs₂'.subst θ) ts' (es.drop qs₁.premises.length) hd₀ hq₂θ hhead_eq
        (hprem_eq ▸ hes₂)
    exact ⟨d', .trans (QEqv.apps_left (.slot he) (es.drop qs₁.premises.length)) h1, h2⟩

/-- **Closing substitution soundness**: after closing `(θ, ρ)`, every `QEntBound` derivation
(including quantified givens and transitive quantified projections) is `QEqv`-equivalent to a
closed derivation of `qs.map (·.subst θ)`. -/
theorem qclosed_rep (h : QCoherent P lt slotLt clsLt instLt)
    {Δ : List Cn} {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses P Δ θ ρ) {qs : List Cn} {ds : List QDict}
    (he : QEntBound P (SlotOKAt P) Δ θ qs ds) :
    ∃ ds', QEnt P [] (qs.map (·.subst θ)) ds' ∧ All2 (QEqv P) (ds.map (·.subst ρ)) ds' := by
  induction he with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨d₁, e₁, a₁⟩ := ih₁
    obtain ⟨ds₂, e₂, a₂⟩ := ih₂
    cases a₁ with
    | cons r a => cases a; exact ⟨_, .cons e₁ e₂, .cons r a₂⟩
  | given hc hserv =>
    obtain ⟨d₁, h1, h2⟩ := qclo_rep hρ hc
    obtain ⟨d₂, h3, h4⟩ := qent_serves h _ h2 (hserv.subst θ)
    exact ⟨[d₂], h4, .cons (.trans h1 h3) .nil⟩
  | @qgiven Q p qs ts es hcq hserv _ ih =>
    obtain ⟨es', hes', ha⟩ := ih
    obtain ⟨d₁, h1, h2⟩ := qcloQ_rep hρ hcq hes'
    obtain ⟨d₂, h3, h4⟩ := qent_serves h _ h2 (hserv.subst θ)
    have heval : QEqv P ((p.eval es).subst ρ) ((p.subst ρ).eval es') := by
      rw [QPath.eval_subst]
      exact (p.subst ρ).eval_congr ha
    exact ⟨[d₂], h4, .cons (.trans heval (.trans h1 h3)) .nil⟩
  | prim h1 h2 =>
    exact ⟨[_], .prim h1 (h.prims_subst h2), .cons (.primSub h1 h2) .nil⟩
  | @strct C τ ts ds h1 h2 _ ih =>
    obtain ⟨ds', e, a⟩ := ih
    refine ⟨[qapps (.strct C (τ.subst θ)) ds'], ?_, .cons ?_ .nil⟩
    · have : (ts.map fun t => (⟨C, [t]⟩ : Cn)).map (·.subst θ) =
          (ts.map (·.subst θ)).map fun t => (⟨C, [t]⟩ : Cn) := by
        simp [List.map_map, Function.comp_def, Cn.subst]
      rw [this] at e
      exact .strct h1 (h.fields_subst h2) e
    · simp only [qapps_subst]; exact QEqv.apps (.strctSub h1 h2) a
  | @inst Q I ins σ ds h1 h2 _ ih =>
    obtain ⟨ds', e, a⟩ := ih
    refine ⟨[qapps (.inst I) ds'], ?_, .cons ?_ .nil⟩
    · refine .inst (σ := fun n => (σ n).subst θ) h1 ?_ ?_
      · have hs := h2.subst θ
        have hhead : (⟨ins.cls, ins.head.map (·.subst σ)⟩ : Cn).subst θ =
            ⟨ins.cls, ins.head.map (·.subst fun n => (σ n).subst θ)⟩ := by
          simp only [Cn.subst, Cn.mk.injEq, true_and, List.map_map]
          exact List.map_congr_left fun t _ => Ty.subst_comp t σ θ
        rwa [hhead] at hs
      · have : ins.ctx.map (fun c => c.subst fun n => (σ n).subst θ) =
            (ins.ctx.map (·.subst σ)).map (·.subst θ) := by
          rw [List.map_map]
          exact List.map_congr_left fun c _ => (Cn.subst_comp c σ θ).symm
        rw [this]; exact e
    · simp only [qapps_subst]; exact QEqv.apps .refl a

/-! ### Uniqueness of closed derivations (`qclosed_unique_common`, `qclosed_unique`) -/

/-- **Uniqueness under a common query (K1', K5, K6)**: two closed derivations whose constraints
both serve a common query `Q₀` yield `QEqv`-equivalent dictionaries. -/
theorem qclosed_unique_common (h : QCoherent P lt slotLt clsLt instLt) (Q₀ : Cn) :
    ∀ {Q₁ Q₂ : Cn} {d₁ d₂ : QDict},
      QServes P Q₀ Q₁ → QServes P Q₀ Q₂ →
      QEnt P [] [Q₁] [d₁] → QEnt P [] [Q₂] [d₂] → QEqv P d₁ d₂ := by
  induction Q₀ using h.lt_wf.induction with
  | _ Q₀ ih =>
    intro Q₁ Q₂ d₁ d₂ hs₁ hs₂ h₁ h₂
    rcases h₁.single with ⟨_, hc₁, _⟩ | ⟨_, _, _, _, hcq₁, _, _, _⟩ |
        ⟨p₁, hp₁, hpr₁, rfl⟩ | ⟨C₁, τ₁, ts₁, ds₁, rfl, hC₁, hf₁, hds₁, rfl⟩ |
        ⟨I₁, ins₁, σ₁, ds₁, hI₁, hserv₁, hds₁, rfl⟩
    · exact hc₁.not_nil.elim
    · exact hcq₁.not_nil.elim
    · rcases h₂.single with ⟨_, hc₂, _⟩ | ⟨_, _, _, _, hcq₂, _, _, _⟩ |
          ⟨p₂, hp₂, hpr₂, rfl⟩ | ⟨C₂, τ₂, ts₂, ds₂, rfl, hC₂, hf₂, -, rfl⟩ |
          ⟨I₂, ins₂, σ₂, ds₂, hI₂, hserv₂, -, rfl⟩
      · exact hc₂.not_nil.elim
      · exact hcq₂.not_nil.elim
      · have hinv : ∀ j, P.asVarEnv.clsVar Q₀.cls j = .inv ∨ P.asVarEnv.clsVar Q₀.cls j = .bi :=
          fun j => .inl (hs₁.1 ▸ h.primVar hp₁ j)
        obtain rfl := Cn.Serves.eq_of_inv hinv hs₁
        obtain rfl := Cn.Serves.eq_of_inv hinv hs₂
        rw [hpr₁] at hpr₂; cases hpr₂; exact .refl
      · have hcc : C₂ = Q₁.cls := hs₂.1.trans hs₁.1.symm
        subst hcc; rw [h.primStruct hp₁] at hC₂; cases hC₂
      · exact (h.k6prim hp₁ hI₂ ((hserv₂.1.trans hs₂.1).trans hs₁.1.symm)).elim
    · rcases h₂.single with ⟨_, hc₂, _⟩ | ⟨_, _, _, _, hcq₂, _, _, _⟩ |
          ⟨p₂, hp₂, -, rfl⟩ | ⟨C₂, τ₂, ts₂, ds₂, rfl, hC₂, hf₂, hds₂, rfl⟩ |
          ⟨I₂, ins₂, σ₂, ds₂, hI₂, hserv₂, -, rfl⟩
      · exact hc₂.not_nil.elim
      · exact hcq₂.not_nil.elim
      · have hcc : C₁ = Q₂.cls := hs₁.1.trans hs₂.1.symm
        subst hcc; rw [h.primStruct hp₂] at hC₁; cases hC₁
      · cases Q₀ with
        | mk C₀ args₀ =>
          have hC10 : C₁ = C₀ := hs₁.1
          have hC20 : C₂ = C₀ := hs₂.1
          subst C₁; subst C₂
          cases args₀ with
          | nil => exact absurd hs₁.2.1 (Nat.zero_ne_add_one 0)
          | cons τ₀ rest =>
            cases rest with
            | cons _ _ => exact absurd (Nat.succ.inj hs₁.2.1) (Nat.succ_ne_zero _)
            | nil =>
              obtain ⟨hlen, hfs⟩ := h.fields_serves hC₁ hf₁ hf₂ hs₁ hs₂
              have key : ∀ (us vs : List Ty) (es₁ es₂ : List QDict),
                  us.length = vs.length →
                  (∀ (j : Nat) (u v : Ty), us[j]? = some u → vs[j]? = some v →
                    ∃ q, lt q ⟨C₀, [τ₀]⟩ ∧ QServes P q ⟨C₀, [u]⟩ ∧ QServes P q ⟨C₀, [v]⟩) →
                  QEnt P [] (us.map fun t => ⟨C₀, [t]⟩) es₁ →
                  QEnt P [] (vs.map fun t => ⟨C₀, [t]⟩) es₂ →
                  All2 (QEqv P) es₁ es₂ := by
                intro us
                induction us with
                | nil =>
                  intro vs es₁ es₂ hlu _ he₁ he₂
                  cases vs with
                  | nil => cases he₁; cases he₂; exact .nil
                  | cons _ _ => exact absurd hlu (Nat.zero_ne_add_one _)
                | cons u us ihu =>
                  intro vs es₁ es₂ hlu hq he₁ he₂
                  cases vs with
                  | nil => exact absurd hlu (Nat.add_one_ne_zero _)
                  | cons v vs =>
                    obtain ⟨e₁, es₁', rfl, ha₁, hb₁⟩ := he₁.uncons
                    obtain ⟨e₂, es₂', rfl, ha₂, hb₂⟩ := he₂.uncons
                    obtain ⟨q, hlt, hq₁, hq₂⟩ := hq 0 u v rfl rfl
                    exact .cons (ih q hlt hq₁ hq₂ ha₁ ha₂)
                      (ihu vs es₁' es₂' (Nat.succ.inj hlu)
                        (fun j x y hx hy => hq (j + 1) x y hx hy)
                        hb₁ hb₂)
              have a := key ts₁ ts₂ ds₁ ds₂ hlen hfs hds₁ hds₂
              exact QEqv.apps (.strctLe hC₁ hf₁ hf₂ ⟨τ₀, hs₁, hs₂⟩) a
      · exact (h.k6struct hC₁ hf₁ hI₂ hs₁ (hs₂.trans hserv₂)).elim
    · rcases h₂.single with ⟨_, hc₂, _⟩ | ⟨_, _, _, _, hcq₂, _, _, _⟩ |
          ⟨p₂, hp₂, -, rfl⟩ | ⟨C₂, τ₂, ts₂, ds₂, rfl, hC₂, hf₂, -, rfl⟩ |
          ⟨I₂, ins₂, σ₂, ds₂, hI₂, hserv₂, hds₂, rfl⟩
      · exact hc₂.not_nil.elim
      · exact hcq₂.not_nil.elim
      · exact (h.k6prim hp₂ hI₁ ((hserv₁.1.trans hs₁.1).trans hs₂.1.symm)).elim
      · exact (h.k6struct hC₂ hf₂ hI₁ hs₂ (hs₁.trans hserv₁)).elim
      · have hsI₁ : QServes P Q₀ ⟨ins₁.cls, ins₁.head.map (·.subst σ₁)⟩ := hs₁.trans hserv₁
        have hsI₂ : QServes P Q₀ ⟨ins₂.cls, ins₂.head.map (·.subst σ₂)⟩ := hs₂.trans hserv₂
        have hII := h.k1' hI₁ hI₂ hsI₁ hsI₂
        subst hII; rw [hI₁] at hI₂; cases hI₂
        have hmono := h.k5mono hI₁ hsI₁ hsI₂
        have key : ∀ (cs : List Cn) (es₁ es₂ : List QDict),
            (∀ c ∈ cs, ∃ q, lt q Q₀ ∧ QServes P q (c.subst σ₁) ∧ QServes P q (c.subst σ₂)) →
            QEnt P [] (cs.map (·.subst σ₁)) es₁ →
            QEnt P [] (cs.map (·.subst σ₂)) es₂ →
            All2 (QEqv P) es₁ es₂ := by
          intro cs
          induction cs with
          | nil => intro es₁ es₂ _ he₁ he₂; cases he₁; cases he₂; exact .nil
          | cons c cs ihc =>
            intro es₁ es₂ hm he₁ he₂
            obtain ⟨e₁, es₁', rfl, ha₁, hb₁⟩ := he₁.uncons
            obtain ⟨e₂, es₂', rfl, ha₂, hb₂⟩ := he₂.uncons
            obtain ⟨q, hlt, hq₁, hq₂⟩ := hm c List.mem_cons_self
            exact .cons (ih q hlt hq₁ hq₂ ha₁ ha₂)
              (ihc es₁' es₂' (fun c' hc' => hm c' (List.mem_cons_of_mem _ hc')) hb₁ hb₂)
        exact QEqv.apps .refl (key ins₁.ctx ds₁ ds₂ hmono hds₁ hds₂)

/-- Closed derivations of the same constraint list are unique up to `QEqv`. -/
theorem qclosed_unique (h : QCoherent P lt slotLt clsLt instLt)
    {qs : List Cn} {ds₁ ds₂ : List QDict}
    (h₁ : QEnt P [] qs ds₁) (h₂ : QEnt P [] qs ds₂) : All2 (QEqv P) ds₁ ds₂ := by
  induction qs generalizing ds₁ ds₂ with
  | nil => cases h₁; cases h₂; exact .nil
  | cons Q qs ih =>
    obtain ⟨d₁, ds₁', rfl, e₁, t₁⟩ := h₁.uncons
    obtain ⟨d₂, ds₂', rfl, e₂, t₂⟩ := h₂.uncons
    exact .cons (qclosed_unique_common h Q (.refl Q) (.refl Q) e₁ e₂) (ih t₁ t₂)

end Flick.Elab
