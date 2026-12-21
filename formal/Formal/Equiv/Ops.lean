import Formal.Equiv.Dec
import Formal.StepSites

/-!
# Contextual equivalence: the operations of a step on related values

Values related at `top` have related fields (`Sim.field`), updates (`Sim.setField`) and matches
(`Sim.matchP`); the values a match binds substitute as related substitutions (`SubR.inst`).
-/

namespace Flick.Equiv

open Flick.Elab (All2 ORel)

variable {W : World}

theorem SubR.inst {vs ws : List Tm}
    (h : All2 (fun a b => (∀ y, y ≠ .park → Sim W y a b) ∧ b.NoIns ∧ Value a ∧ Value b) vs ws) :
    SubR W (Flick.inst vs) (Flick.inst ws) := by
  intro i
  unfold Flick.inst
  have hl := h.length
  by_cases hi : i < vs.length
  · rw [dite_eq_left hi, dite_eq_left (hl ▸ hi)]
    obtain ⟨hs, hn, hva, hvb⟩ := h.get i hi (hl ▸ hi)
    exact ⟨hs, hn, .inr hva, .inr hvb⟩
  · rw [dite_eq_right hi, dite_eq_right (hl ▸ hi), hl]
    exact ⟨fun _ hy => .var hy, by simp [Tm.NoIns, Tm.Has], .inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩

/-- A value as a substituted term. -/
theorem Sim.sub {x : Pos} {a b : Tm} (h : Sim W x a b) (ha : Value a) (hb : Value b) :
    (∀ y, y ≠ .park → Sim W y a b) ∧ b.NoIns ∧ Value a ∧ Value b :=
  ⟨fun y _ => h.value_any ha hb y, h.value_noIns hb, ha, hb⟩

theorem All2.mem_right {α β : Type} {R : α → β → Prop} {P : β → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → (∀ b ∈ l', P b) → All2 (fun a b => R a b ∧ P b) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons r h, hp => .cons ⟨r, hp _ (List.mem_cons_self ..)⟩
      (All2.mem_right h fun b hb => hp b (List.mem_cons_of_mem _ hb))

theorem value_rcons_tail {l : Label} {e r : Tm} (h : Value (.rcons l e r)) : Value r := by
  cases h; assumption

/-- Fields of related values or records of dictionaries; the pairs of globals stand at neither. -/
theorem Sim.field {x : Pos} {r r₂ : Tm} (h : Sim W x r r₂) (hx : x = .top) (hl : W.B → W.E → r.EtaOk)
    (hr : W.B → W.E → r₂.EtaOk) (hvl : W.B → W.E → Value r ∨ r.DSpine)
    (hvr : W.B → W.E → Value r₂ ∨ r₂.DSpine) (l : Label) :
    ORel (Sim W .top) (r.field l) (r₂.field l) := by
  induction h with
  | rcons _ h₁ _ _ ihr =>
    subst hx
    simp only [Tm.field]
    split
    · exact h₁
    · exact ihr rfl (fun h h' => (hl h h').2) (fun h h' => (hr h h').2)
        (fun h h' => (hvl h h').imp value_rcons_tail id) (fun h h' => (hvr h h').imp value_rcons_tail id)
  | drec _ _ ih =>
    simp only [Tm.field]
    exact ih rfl (fun h h' => (hl h h').1) (fun h h' => (hr h h').1) (fun h h' => .inr (hl h h').2)
      (fun h h' => .inr (hr h h').2)
  | globA hB hE => exact (hvl hB hE).elim (fun h => nomatch h) (fun h => nomatch h)
  | globC hB hE => exact (hvr hB hE).elim (fun h => nomatch h) (fun h => nomatch h)
  | betaA hB hE => exact (hvl hB hE).elim (fun h => absurd h not_value_beta) (fun h => nomatch h)
  | projA hB hE => exact (hvl hB hE).elim (fun h => nomatch h) (fun h => nomatch h)
  | projC hB hE => exact (hvr hB hE).elim (fun h => nomatch h) (fun h => nomatch h)
  | betaC hB hE => exact (hvr hB hE).elim (fun h => absurd h not_value_beta) (fun h => nomatch h)
  | etaA hB hE hbe hf hf' hs _ => simp [Tm.field, inert_field (etaA_inert (hl hB hE) hbe hf hf' hs), ORel]
  | etaC hB hE hbe hf hf' hs _ => simp [Tm.field, inert_field (etaC_inert (hr hB hE) hbe hf hf' hs), ORel]
  | _ =>
    first | (simp [Tm.field, ORel]; done) | (cases hx; done) | (subst hx; contradiction)

/-- A value related to a spine of fields is one. -/
theorem Sim.dspine_r {x : Pos} {r r₂ : Tm} (h : Sim W x r r₂) (hx : x = .top) (hs : r.DSpine)
    (hr : W.B → W.E → r₂.EtaOk) (hv : Value r₂) : r₂.DSpine := by
  induction h with
  | rnil => trivial
  | rcons _ _ _ _ ihr => subst hx; exact ihr rfl hs (fun h h' => (hr h h').2) (value_rcons_tail hv)
  | @etaC _ f _ _ hB hE hbe hf hf' hs' _ =>
    rcases etaC_inert (hr hB hE) hbe hf hf' hs' with h | ⟨j, hj⟩ <;>
      cases f <;> simp_all [Tm.FnShape, Tm.DSpine]
  | _ =>
    first
      | (simp [Tm.DSpine] at hs; done)
      | (cases hx; done)
      | (subst hx; contradiction)
      | (cases hv; done)
      | exact absurd hv not_value_beta

/-- A value related to a spine of fields is one, the other way round. -/
theorem Sim.dspine_l {x : Pos} {r r₂ : Tm} (h : Sim W x r r₂) (hx : x = .top) (hs : r₂.DSpine)
    (hl : W.B → W.E → r.EtaOk) (hv : Value r) : r.DSpine := by
  induction h with
  | rnil => trivial
  | rcons _ _ _ _ ihr => subst hx; exact ihr rfl hs (fun h h' => (hl h h').2) (value_rcons_tail hv)
  | @etaA _ f f' _ hB hE hbe hf hf' hs' _ =>
    rcases etaA_inert (hl hB hE) hbe hf hf' hs' with h | ⟨j, hj⟩ <;>
      cases f' <;> simp_all [Tm.FnShape, Tm.DSpine]
  | _ =>
    first
      | (simp [Tm.DSpine] at hs; done)
      | (cases hx; done)
      | (subst hx; contradiction)
      | (cases hv; done)
      | exact absurd hv not_value_beta

theorem Sim.setField {v v₂ w w₂ : Tm} (h : Sim W .top v v₂) (hw : Sim W .top w w₂)
    (hl : W.B → W.E → v.EtaOk) (hr : W.B → W.E → v₂.EtaOk) (hvl : W.B → W.E → Value v)
    (hvr : W.B → W.E → Value v₂) (l : Label) :
    ORel (Sim W .top) (v.setField l w) (v₂.setField l w₂) := by
  generalize hx : Pos.top = x at h
  induction h with
  | rcons hp h₁ _ _ ihr =>
    subst hx
    simp only [Tm.setField]
    split
    · exact .rcons hp hw ‹_›
    · have := ihr (fun h h' => (hl h h').2) (fun h h' => (hr h h').2)
        (fun h h' => value_rcons_tail (hvl h h')) (fun h h' => value_rcons_tail (hvr h h')) rfl
      revert this
      cases (_ : Tm).setField l w <;> cases (_ : Tm).setField l w₂ <;>
        simp [ORel] <;> exact fun h => .rcons hp h₁ h
  | etaA hB hE hbe hf hf' hs _ =>
    simp [Tm.setField, inert_setField (etaA_inert (hl hB hE) hbe hf hf' hs), ORel]
  | etaC hB hE hbe hf hf' hs _ =>
    simp [Tm.setField, inert_setField (etaC_inert (hr hB hE) hbe hf hf' hs), ORel]
  | globA hB hE => exact nomatch hvl hB hE
  | globC hB hE => exact nomatch hvr hB hE
  | betaA hB hE => exact absurd (hvl hB hE) not_value_beta
  | betaC hB hE => exact absurd (hvr hB hE) not_value_beta
  | projA hB hE => exact nomatch hvl hB hE
  | projC hB hE => exact nomatch hvr hB hE
  | _ =>
    first | (simp [Tm.setField, ORel]; done) | (cases hx; done) | (subst hx; contradiction)

theorem ORel.app {α β : Type} {R : α → β → Prop} {o : Option (List α)} {o' : Option (List β)}
    (h : ORel (All2 R) o o') {f : List α → Option (List α)} {g : List β → Option (List β)}
    (hf : ∀ a b, All2 R a b → ORel (All2 R) (f a) (g b)) : ORel (All2 R) (o.bind f) (o'.bind g) :=
  Flick.Elab.ORel.bind h hf

/-- `bind` of related options, the continuation knowing what it binds. -/
theorem ORel.bind' {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {o : Option α}
    {o' : Option β} (h : ORel R o o') {f : α → Option γ} {g : β → Option δ}
    (hf : ∀ a b, o = some a → o' = some b → R a b → ORel R' (f a) (g b)) :
    ORel R' (o.bind f) (o'.bind g) := by
  cases o <;> cases o' <;> simp_all [ORel]

set_option maxHeartbeats 800000 in
/-- **Related values match alike** where typing keeps their expansions and lets no pattern read a
λ as data (`Tm.EtaOk`, `PatLam`). -/
theorem Sim.matchP {p : Pat} : ∀ {v v₂ : Tm}, Sim W .top v v₂ → (W.B → W.E → v.EtaOk) → (W.B → W.E → v₂.EtaOk) →
    (W.B → W.E → PatLam p v) → (W.B → W.E → PatLam p v₂) → (W.B → W.E → Value v) →
    (W.B → W.E → Value v₂) → ORel (All2 (Sim W .top)) (Flick.matchP p v) (Flick.matchP p v₂) := by
  induction p with
  | wild => intro v v₂ _ _ _ _ _ _ _; exact .nil
  | var => intro v v₂ h _ _ _ _ _ _; exact .cons h .nil
  | lit l =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    generalize hx : Pos.top = x at h
    cases h with
    | etaA hB hE hbe hf hf' hs _ =>
      rw [inert_matchP (etaA_inert (hl hB hE) hbe hf hf' hs) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp [Flick.matchP, ORel]
    | etaC hB hE hbe hf hf' hs _ =>
      rw [inert_matchP (etaC_inert (hr hB hE) hbe hf hf' hs) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp [Flick.matchP, ORel]
    | globA hB hE => exact nomatch hvl hB hE
    | globC hB hE => exact nomatch hvr hB hE
    | betaA hB hE => exact absurd (hvl hB hE) not_value_beta
    | betaC hB hE => exact absurd (hvr hB hE) not_value_beta
    | projA hB hE => exact nomatch hvl hB hE
    | projC hB hE => exact nomatch hvr hB hE
    | _ =>
      clear hl hr hpl hpr hvl hvr
      (try (cases hx; done)) <;> (try (subst hx; contradiction)) <;> (try subst hx) <;>
        simp only [Flick.matchP] <;> (try split) <;> simp [ORel] <;> exact .nil
  | ctor K =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    generalize hx : Pos.top = x at h
    cases h with
    | etaA hB hE => simpa [PatLam] using hpl hB hE
    | etaC hB hE => simpa [PatLam] using hpr hB hE
    | globA hB hE => exact nomatch hvl hB hE
    | globC hB hE => exact nomatch hvr hB hE
    | betaA hB hE => exact absurd (hvl hB hE) not_value_beta
    | betaC hB hE => exact absurd (hvr hB hE) not_value_beta
    | projA hB hE => exact nomatch hvl hB hE
    | projC hB hE => exact nomatch hvr hB hE
    | _ =>
      clear hl hr hpl hpr hvl hvr
      (try (cases hx; done)) <;> (try (subst hx; contradiction)) <;> (try subst hx) <;>
        simp only [Flick.matchP] <;> (try split) <;> simp [ORel] <;> exact .nil
  | app p q ihp ihq =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    generalize hx : Pos.top = x at h
    cases h with
    | etaA hB hE => simpa [PatLam] using hpl hB hE
    | etaC hB hE => simpa [PatLam] using hpr hB hE
    | app _ h₁ h₂ =>
      subst hx
      simp only [Flick.matchP]
      exact ORel.bind' (ihp h₁ (fun h h' => (hl h h').1) (fun h h' => (hr h h').1) (fun h h' => (hpl h h').1)
        (fun h h' => (hpr h h').1) (fun h h' => (app_value_parts (hvl h h')).1)
        (fun h h' => (app_value_parts (hvr h h')).1)) fun a b ha hb hab =>
        Flick.Elab.ORel.bind (ihq h₂ (fun h h' => (hl h h').2) (fun h h' => (hr h h').2)
          (fun h h' => (hpl h h').2 _ ha) (fun h h' => (hpr h h').2 _ hb)
          (fun h h' => (app_value_parts (hvl h h')).2) (fun h h' => (app_value_parts (hvr h h')).2))
          fun c d hcd => Flick.Elab.All2.app hab hcd
    | globA hB hE => exact nomatch hvl hB hE
    | globC hB hE => exact nomatch hvr hB hE
    | betaA hB hE => exact absurd (hvl hB hE) not_value_beta
    | betaC hB hE => exact absurd (hvr hB hE) not_value_beta
    | projA hB hE => exact nomatch hvl hB hE
    | projC hB hE => exact nomatch hvr hB hE
    | _ =>
      clear hl hr hpl hpr hvl hvr
      (try (cases hx; done)) <;> (try (subst hx; contradiction)) <;> (try subst hx) <;>
        simp only [Flick.matchP] <;> try trivial
  | rany =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    generalize hx : Pos.top = x at h
    cases h with
    | etaA hB hE hbe hf hf' hs _ =>
      rw [inert_matchP (etaA_inert (hl hB hE) hbe hf hf' hs) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp [Flick.matchP, ORel]
    | etaC hB hE hbe hf hf' hs _ =>
      rw [inert_matchP (etaC_inert (hr hB hE) hbe hf hf' hs) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp [Flick.matchP, ORel]
    | globA hB hE => exact nomatch hvl hB hE
    | globC hB hE => exact nomatch hvr hB hE
    | betaA hB hE => exact absurd (hvl hB hE) not_value_beta
    | betaC hB hE => exact absurd (hvr hB hE) not_value_beta
    | projA hB hE => exact nomatch hvl hB hE
    | projC hB hE => exact nomatch hvr hB hE
    | _ =>
      clear hl hr hpl hpr hvl hvr
      (try (cases hx; done)) <;> (try (subst hx; contradiction)) <;> (try subst hx) <;>
        simp [Flick.matchP, ORel] <;> exact .nil
  | rfield l p r ihp ihr =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    simp only [Flick.matchP]
    exact ORel.bind' (h.field rfl hl hr (fun h h' => .inl (hvl h h')) (fun h h' => .inl (hvr h h')) l)
      fun a b ha hb hab =>
      Flick.Elab.ORel.bind (ihp hab (fun h h' => (hl h h').field ha) (fun h h' => (hr h h').field hb)
        (fun h h' => ((hpl h h').1 _ ha).2) (fun h h' => ((hpr h h').1 _ hb).2)
        (fun h h' => ((hpl h h').1 _ ha).1) (fun h h' => ((hpr h h').1 _ hb).1)) fun c d hcd =>
          Flick.Elab.ORel.bind (ihr h hl hr (fun h h' => (hpl h h').2) (fun h h' => (hpr h h').2) hvl hvr)
            fun e f hef => Flick.Elab.All2.app hcd hef
  | or p q ihp ihq =>
    intro v v₂ h hl hr hpl hpr hvl hvr
    exact Flick.Elab.ORel.or (ihp h hl hr (fun h h' => (hpl h h').1) (fun h h' => (hpr h h').1) hvl hvr)
      (ihq h hl hr (fun h h' => (hpl h h').2) (fun h h' => (hpr h h').2) hvl hvr)

theorem All2.mem_left {α β : Type} {R : α → β → Prop} {P : α → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → (∀ a ∈ l, P a) → All2 (fun a b => R a b ∧ P a) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons r h, hp => .cons ⟨r, hp _ (List.mem_cons_self ..)⟩
      (All2.mem_left h fun a ha => hp a (List.mem_cons_of_mem _ ha))

/-- Matched values as related substitutions. -/
theorem Sim.matchP_sub {p : Pat} {v v₂ : Tm} (h : Sim W .top v v₂) (hv : Value v) (hv₂ : Value v₂)
    (hl : W.B → W.E → v.EtaOk) (hr : W.B → W.E → v₂.EtaOk) (hpl : W.B → W.E → PatLam p v) (hpr : W.B → W.E → PatLam p v₂)
    {δ : List Tm} (hm : Flick.matchP p v = some δ)
    (hδv : ∀ w ∈ δ, Value w) (hδ₂v : ∀ δ₂, Flick.matchP p v₂ = some δ₂ → ∀ w ∈ δ₂, Value w) :
    ∃ δ₂, Flick.matchP p v₂ = some δ₂ ∧ SubR W (inst δ) (inst δ₂) := by
  obtain ⟨δ₂, h₂, hδ⟩ := (Sim.matchP (p := p) h hl hr hpl hpr (fun _ _ => hv) (fun _ _ => hv₂)).some_left hm
  have hn := h.value_noIns hv₂
  have h₁ := All2.mem_right hδ (P := fun b => b.NoIns ∧ Value b) fun b hb =>
    ⟨fun hi => hn (matchP_has p h₂ b hb hi), hδ₂v δ₂ h₂ b hb⟩
  have h₃ := All2.mem_left h₁ (P := Value) hδv
  refine ⟨δ₂, h₂, SubR.inst (Flick.Elab.All2.mono h₃ fun a b ⟨⟨hs, hnb, hvb⟩, hva⟩ => ?_)⟩
  refine ⟨fun y hy => ?_, hnb, hva, hvb⟩
  cases y
  · exact hs.lower
  · exact hs
  · exact (hy rfl).elim

end Flick.Equiv
