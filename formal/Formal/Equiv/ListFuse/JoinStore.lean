import Formal.Equiv.ListFuse.JoinDecomp

namespace Flick.Equiv

section PureJoin

open Flick.Elab

/-! ### Store, region, match, and head-step join lemmas -/

theorem not_pstep_lazy {root : Roots} {e t' : Tm} (h : PStep root (.lazy e) t') : False := by
  obtain ⟨E, r, _, hE, hr, hq, -, hs⟩ := h.inv
  cases E with
  | nil =>
    simp only [Flick.plug] at hq
    subst hq
    rcases hs with hh | ⟨_, he, _⟩ <;> first | cases hh | cases he
  | cons F tail =>
    exfalso
    exact plug_ne_lazy (F :: tail) _ (by simp) hq.symm
where
  plug_ne_lazy : ∀ (E : List Frame) (x : Tm), E ≠ [] → Flick.plug E x ≠ .lazy e
    | [], _, h => (h rfl).elim
    | F :: E, x, _ => by
      by_cases hE : E = []
      · subst hE; cases F <;> simp [Flick.plug, Frame.plug]
      · exact plug_ne_lazy E (F.plug x) hE

theorem pstep_force {root : Roots} {e t' : Tm} (h : PStep root (.force e) t') :
    ∃ e', t' = .force e' ∧ PStep root e e' := by
  obtain ⟨E, r, r', hE, _, hq, hq', hs⟩ := h.inv
  rcases snoc_or E with rfl | ⟨E', F, rfl⟩
  · simp only [Flick.plug] at hq
    subst hq
    rcases hs with hh | ⟨_, he, _⟩ <;> first | cases hh | cases he
  · rw [plug_snoc] at hq hq'
    cases F <;> simp only [Frame.plug] at hq <;> cases hq
    subst hq'
    have hE' : OkE E' := fun _ hF => hE _ (List.mem_append_left _ hF)
    rcases hs with hph | ⟨g, rfl, hg⟩
    · exact ⟨_, rfl, .head hE' hph⟩
    · exact ⟨_, rfl, .glob hE' hg⟩

theorem psteps_force_val {root : Roots} {e v : Tm} (hv : Value v) (h : PSteps root (.force e) v) :
    False := by
  generalize hx : Tm.force e = x at h
  induction h generalizing e with
  | refl => subst hx; cases hv
  | step hs _ ih =>
    subst hx
    obtain ⟨e', rfl, _⟩ := pstep_force hs
    exact ih hv rfl

theorem pstep_await {root : Roots} {e t' : Tm} (h : PStep root (.await e) t') :
    ∃ e', t' = .await e' ∧ PStep root e e' := by
  obtain ⟨E, r, r', hE, _, hq, hq', hs⟩ := h.inv
  rcases snoc_or E with rfl | ⟨E', F, rfl⟩
  · simp only [Flick.plug] at hq
    subst hq
    rcases hs with hh | ⟨_, he, _⟩ <;> first | cases hh | cases he
  · rw [plug_snoc] at hq hq'
    cases F <;> simp only [Frame.plug] at hq <;> cases hq
    subst hq'
    have hE' : OkE E' := fun _ hF => hE _ (List.mem_append_left _ hF)
    rcases hs with hph | ⟨g, rfl, hg⟩
    · exact ⟨_, rfl, .head hE' hph⟩
    · exact ⟨_, rfl, .glob hE' hg⟩

theorem psteps_await_val {root : Roots} {e v : Tm} (hv : Value v) (h : PSteps root (.await e) v) :
    False := by
  generalize hx : Tm.await e = x at h
  induction h generalizing e with
  | refl => subst hx; cases hv
  | step hs _ ih =>
    subst hx
    obtain ⟨e', rfl, _⟩ := pstep_await hs
    exact ih hv rfl

theorem JoinTm.lazy_right {v a₁ t₂ : Tm} (hv : Value v) (h : JoinTm v (.lazy a₁) t₂) :
    ∃ a₂, t₂ = .lazy a₂ ∧ JoinTm v a₁ a₂ := by
  cases h with
  | lazy ha => exact ⟨_, rfl, ha⟩
  | pair _ _ _ hpa _ =>
    cases hpa with
    | refl => cases hv
    | step hs _ => exact (not_pstep_lazy hs).elim

theorem JoinTm.lazy_left {v t₁ a₂ : Tm} (hv : Value v) (h : JoinTm v t₁ (.lazy a₂)) :
    ∃ a₁, t₁ = .lazy a₁ ∧ JoinTm v a₁ a₂ := by
  cases h with
  | lazy ha => exact ⟨_, rfl, ha⟩
  | pair _ _ _ _ hpb =>
    cases hpb with
    | refl => cases hv
    | step hs _ => exact (not_pstep_lazy hs).elim

theorem JoinTm.force_right {v a₁ t₂ : Tm} (hv : Value v) (h : JoinTm v (.force a₁) t₂) :
    ∃ a₂, t₂ = .force a₂ ∧ JoinTm v a₁ a₂ := by
  cases h with
  | force ha => exact ⟨_, rfl, ha⟩
  | pair _ _ _ hpa _ => exact (psteps_force_val hv hpa).elim

theorem JoinTm.force_left {v t₁ a₂ : Tm} (hv : Value v) (h : JoinTm v t₁ (.force a₂)) :
    ∃ a₁, t₁ = .force a₁ ∧ JoinTm v a₁ a₂ := by
  cases h with
  | force ha => exact ⟨_, rfl, ha⟩
  | pair _ _ _ _ hpb => exact (psteps_force_val hv hpb).elim

theorem JoinTm.await_right {v o₁ t₂ : Tm} (hv : Value v) (h : JoinTm v (.await o₁) t₂) :
    ∃ o₂, t₂ = .await o₂ ∧ JoinTm v o₁ o₂ := by
  cases h with
  | await ho => exact ⟨_, rfl, ho⟩
  | pair _ _ _ hpa _ => exact (psteps_await_val hv hpa).elim

theorem JoinTm.await_left {v t₁ o₂ : Tm} (hv : Value v) (h : JoinTm v t₁ (.await o₂)) :
    ∃ o₁, t₁ = .await o₁ ∧ JoinTm v o₁ o₂ := by
  cases h with
  | await ho => exact ⟨_, rfl, ho⟩
  | pair _ _ _ _ hpb => exact (psteps_await_val hv hpb).elim

theorem MemJoin.val {v c₁ c₂ : Tm} (hv₁ : Value c₁) (h : MemJoin v c₁ c₂) :
    Value c₂ ∧ JoinTm v c₁ c₂ :=
  ⟨JoinTm.val h hv₁, h⟩

theorem MemJoin.isCell {v c₁ c₂ : Tm} (hv : Value v) (h : MemJoin v c₁ c₂) :
    c₁.IsCell ↔ c₂.IsCell := by
  cases c₁ with
  | lazy a₁ => obtain ⟨a₂, rfl, _⟩ := h.lazy_right hv; simp [Tm.IsCell]
  | force a₁ => obtain ⟨a₂, rfl, _⟩ := h.force_right hv; simp [Tm.IsCell]
  | await o₁ => obtain ⟨o₂, rfl, _⟩ := h.await_right hv; simp [Tm.IsCell]
  | _ =>
    cases c₂ with
    | lazy a₂ => obtain ⟨a₁, he, _⟩ := h.lazy_left hv; cases he
    | force a₂ => obtain ⟨a₁, he, _⟩ := h.force_left hv; cases he
    | await o₂ => obtain ⟨o₁, he, _⟩ := h.await_left hv; cases he
    | _ => simp [Tm.IsCell]

theorem MemJoin.lazy_inv {v a₁ c₂ : Tm} (hv : Value v) (h : MemJoin v (.lazy a₁) c₂) :
    ∃ a₂, c₂ = .lazy a₂ ∧ JoinTm v a₁ a₂ :=
  h.lazy_right hv

theorem MemJoin.running_inv {v a₁ c₂ : Tm} (hv : Value v) (h : MemJoin v (.running a₁) c₂) :
    ∃ a₂, c₂ = .running a₂ ∧ JoinTm v a₁ a₂ :=
  h.force_right hv

theorem MemJoin.running_left {v c₁ a₂ : Tm} (hv : Value v) (h : MemJoin v c₁ (.running a₂)) :
    ∃ a₁, c₁ = .running a₁ ∧ JoinTm v a₁ a₂ :=
  h.force_left hv

theorem MemJoin.done_inv {v o₁ c₂ : Tm} (hv : Value v) (h : MemJoin v (.done o₁) c₂) :
    ∃ o₂, c₂ = .done o₂ ∧ JoinTm v o₁ o₂ :=
  h.await_right hv

theorem MemJoin.done_left {v c₁ o₂ : Tm} (hv : Value v) (h : MemJoin v c₁ (.done o₂)) :
    ∃ o₁, c₁ = .done o₁ ∧ JoinTm v o₁ o₂ :=
  h.await_left hv

theorem MemJoin.settleCell {v : Tm} (hv : Value v) {μ₁ μ₂ : List Tm} {l : Nat} {o₁ o₂ : Tm}
    (hm : All2 (MemJoin v) μ₁ μ₂) (ho : JoinTm v o₁ o₂) :
    All2 (MemJoin v) (settleCell μ₁ l o₁) (settleCell μ₂ l o₂) := by
  unfold Flick.settleCell
  have hiff : (∃ e, μ₁[l]? = some (.running e)) ↔ (∃ e, μ₂[l]? = some (.running e)) := by
    constructor
    · rintro ⟨e₁, h1⟩
      obtain ⟨c₂, h2, hc⟩ := all2_getElem? hm l (.running e₁) h1
      obtain ⟨e₂, rfl, _⟩ := MemJoin.running_inv hv hc
      exact ⟨e₂, h2⟩
    · rintro ⟨e₂, h2⟩
      obtain ⟨c₁, h1, hc⟩ := all2_getElem?_right hm l (.running e₂) h2
      obtain ⟨e₁, rfl, _⟩ := MemJoin.running_left hv hc
      exact ⟨e₁, h1⟩
  split
  · next h1 =>
    have h2 : ∃ e, μ₂[l]? = some (.running e) := hiff.mp h1
    simp only [h2, ↓reduceIte]
    exact all2_set l hm (JoinTm.await ho)
  · next h1 =>
    have h2 : ¬ ∃ e, μ₂[l]? = some (.running e) := fun h => h1 (hiff.mpr h)
    simp only [h2, ↓reduceIte]
    exact hm

theorem MemJoin.resetCell {v : Tm} (hv : Value v) {μ₁ μ₂ : List Tm} {l : Nat}
    (hm : All2 (MemJoin v) μ₁ μ₂) :
    All2 (MemJoin v) (resetCell μ₁ l) (resetCell μ₂ l) := by
  unfold Flick.resetCell
  cases h1 : μ₁[l]? with
  | none =>
    have h2 : μ₂[l]? = none := by
      cases h2' : μ₂[l]? with
      | none => rfl
      | some c₂ =>
        obtain ⟨c₁, h1', _⟩ := all2_getElem?_right hm l c₂ h2'
        rw [h1] at h1'; cases h1'
    simp [h2, hm]
  | some c₁ =>
    obtain ⟨c₂, h2, hc⟩ := all2_getElem? hm l c₁ h1
    simp only [h2]
    cases c₁ with
    | force e₁ =>
      obtain ⟨e₂, rfl, he⟩ := MemJoin.running_inv hv hc
      exact all2_set l hm (JoinTm.lazy he)
    | _ =>
      cases c₂ with
      | force e₂ =>
        obtain ⟨e₁, he', _⟩ := MemJoin.running_left hv hc
        cases he'
      | _ => exact hm

theorem all2_concat_inv {α β : Type} {R : α → β → Prop} {xs : List α} {x : α} {ys : List β}
    (h : All2 R (xs ++ [x]) ys) : ∃ zs z, ys = zs ++ [z] ∧ All2 R xs zs ∧ R x z := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons r h' =>
      cases h'
      exact ⟨[], _, rfl, .nil, r⟩
  | cons a xs ih =>
    cases h with
    | cons ha hr =>
      obtain ⟨zs, z, rfl, hxs, hx⟩ := ih hr
      exact ⟨_ :: zs, z, rfl, .cons ha hxs, hx⟩

theorem RgnJoin.setKid {v : Tm} {Λ₁ Λ₂ : List Rgn} {p j : Nat} {k₁ k₂ : Tm}
    (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hk : JoinTm v k₁ k₂) :
    All2 (RgnJoin v) (Flick.setKid Λ₁ p j k₁) (Flick.setKid Λ₂ p j k₂) := by
  unfold Flick.setKid
  cases h1 : Λ₁[p]? with
  | none =>
    have h2 : Λ₂[p]? = none := by
      cases h2' : Λ₂[p]? with
      | none => rfl
      | some g₂ => obtain ⟨g₁, h1', _⟩ := all2_getElem?_right hΛ p g₂ h2'; rw [h1] at h1'; cases h1'
    simp [h2, hΛ]
  | some g₁ =>
    obtain ⟨g₂, h2, hg⟩ := all2_getElem? hΛ p g₁ h1
    simp only [h2, Flick.setRgn]
    exact all2_set p hΛ ⟨hg.live, all2_set j hg.kids hk, hg.fins⟩

theorem field_noBadDrecOuter {w f : Tm} {o : Label}
    (hf : w.field o = some f) (hn : ¬ w.HasBadDrecOuter) : ¬ f.HasBadDrecOuter := by
  induction w with
  | rcons l e r _ ihr =>
    simp only [Tm.field] at hf
    split at hf
    · cases hf; exact fun h => hn (.inl h)
    · exact ihr hf (fun h => hn (.inr h))
  | drec _ r ih =>
    simp only [Tm.field] at hf
    exact ih hf (fun h => hn (.inr h))
  | _ => simp [Tm.field] at hf

theorem match_typ_inv {e al : Tm} (h : TypAt S (.match_ e al)) :
    ∃ Ψ Θ t t' φ, Typ S Ψ Θ [] e (.ex t φ) ∧ Typ S Ψ Θ [] al (.alts t t' φ) := by
  obtain ⟨Ψ, Θ, t', φ, ht⟩ := h
  generalize hΓ : ([] : List Scheme) = Γ at ht
  generalize hJ : J.ex t' φ = J₀ at ht
  generalize hx : e.match_ al = x at ht
  induction ht generalizing t' φ with
  | conv _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | errVal _ _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | allI hval _ => cases hJ; rw [← hx] at hval; cases hval
  | funcRef _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | match_ he ha _ =>
    cases hJ; cases hΓ; cases hx
    exact ⟨_, _, _, _, _, he, ha⟩
  | _ => cases hJ <;> cases hΓ <;> cases hx

theorem handle_typ_inv {w al : Tm} (h : TypAt S (.handle w al)) :
    ∃ Ψ Θ U E ε₀ H t φ, Value w ∧ Typ S Ψ Θ [] w (.ex U .pure) ∧
      U.hd = .adt E ∧ Row.Sub (.err E U) ε₀.asRow ∧ Typ S Ψ Θ [] al (.halts ε₀ H t φ) := by
  obtain ⟨Ψ, Θ, t, φ, ht⟩ := h
  generalize hΓ : ([] : List Scheme) = Γ at ht
  generalize hJ : J.ex t φ = J₀ at ht
  generalize hx : w.handle al = x at ht
  induction ht generalizing t φ with
  | conv _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | errVal _ _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | allI hval _ => cases hJ; rw [← hx] at hval; cases hval
  | funcRef _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | handle hv hw hU hsub ha _ _ _ =>
    cases hJ; cases hΓ; cases hx
    exact ⟨_, _, _, _, _, _, _, _, hv, hw, hU, hsub, ha⟩
  | _ => cases hJ <;> cases hΓ <;> cases hx


end PureJoin

end Flick.Equiv
