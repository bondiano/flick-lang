import Formal.Equiv.Pure

/-!
# Contextual equivalence: a term that gives a value without effects

The body of a global runs when the global is named, and a field of a dictionary record when it is
projected. Module initialization runs each top-level body once, at the pure stage, in dependency
order: a reference to a global is then a reference to the value its body gives. `Gives R a v`
states that `a` gives `v` so: `a` is the value `v`, or a closed term that is no value and runs
purely to `v` (`PSteps`, a total run, not only `PureEval`), every state of the run pure.

A thread whose focus is such a term steps only inside it, by a pure step that keeps the store and
the regions (`PureEval.step_plug`), and the run reaches `v` and no other value (`PSteps.det`).
-/

namespace Flick.Equiv

/-- `a` gives the value `v` without effects: `a` is `v`, or a closed term that is no value and
runs purely to `v`, every state of the run pure. -/
def Gives (R : Roots) (a v : Tm) : Prop :=
  (a = v ∧ Value v) ∨ (a.Closed ∧ v.Closed ∧ ¬ Value a ∧ PureEval R a ∧ PSteps R a v ∧ Value v)

section
variable {R : Roots} {a v : Tm}

theorem Gives.of_value (h : Value v) : Gives R v v := .inl ⟨rfl, h⟩

theorem Gives.value (h : Gives R a v) : Value v := by
  rcases h with ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩ <;> exact h

theorem Gives.closed (h : Gives R a v) (hc : a.Closed) : v.Closed := by
  rcases h with ⟨rfl, -⟩ | ⟨-, h, -⟩
  · exact hc
  · exact h

theorem Gives.psteps (h : Gives R a v) : PSteps R a v := by
  rcases h with ⟨rfl, -⟩ | ⟨-, -, -, -, h, -⟩
  · exact .refl
  · exact h

/-- A map that keeps values and closed terms keeps what a term gives. -/
theorem Gives.map {f : Tm → Tm} (hf : ∀ {u}, Value u → Value (f u))
    (hc : ∀ {u : Tm}, u.Closed → f u = u) (h : Gives R a v) : Gives R (f a) (f v) := by
  rcases h with ⟨rfl, hv⟩ | ⟨ha, hv, rest⟩
  · exact .inl ⟨rfl, hf hv⟩
  · rw [hc ha, hc hv]; exact .inr ⟨ha, hv, rest⟩

theorem Gives.subst (σ : Nat → Tm) (h : Gives R a v) : Gives R (a.subst σ) (v.subst σ) :=
  h.map (fun hv => hv.subst) fun hc => hc.subst σ

theorem Gives.rename (ξ : Nat → Nat) (h : Gives R a v) : Gives R (a.rename ξ) (v.rename ξ) :=
  h.map (fun hv => hv.rename) fun hc => hc.rename ξ

end

/-- A pure run from a value stays there. -/
theorem PSteps.of_value {R : Roots} {v t : Tm} (h : PSteps R v t) (hv : Value v) : t = v := by
  cases h with
  | refl => rfl
  | step s _ => exact (s.not_value hv).elim

/-- A pure run to a value goes on from the state its first step reaches. -/
theorem PSteps.rest {R : Roots} {a a₁ v : Tm} (h : PSteps R a v) (hv : Value v)
    (hs : PStep R a a₁) : PSteps R a₁ v := by
  cases h with
  | refl => exact (hs.not_value hv).elim
  | step s h' => rwa [PStep.det hs s]

/-- **A thread whose focus is a pure term that is no value steps inside it**, by a pure step of the
term that keeps the store and the regions. -/
theorem PureEval.step_plug {root : Roots} {l : Lbl} {Λ Λ' : List Rgn} {μ μ' : List Tm}
    {E₁ : List Frame} {a t' : Tm} (hE₁ : OkE E₁) (hpe : PureEval root a) (hnv : ¬ Value a)
    (hs : Step root l Λ μ (plug E₁ a) (.cfg Λ' μ' t')) :
    l = .pure ∧ Λ' = Λ ∧ μ' = μ ∧ ∃ a₁, PStep root a a₁ ∧ t' = plug E₁ a₁ := by
  have split : ∀ {E : List Frame} {r : Tm}, OkE E → Redex r → plug E r = plug E₁ a →
      ∃ E₀, E = E₀ ++ E₁ ∧ OkE E₀ ∧ a = plug E₀ r :=
    fun hE hr hq => decomp_plug_nonval hr hnv hE hE₁ hq
  have split_raise : ∀ {E : List Frame} {F : Frame} {v : Tm}, OkE E → F.ok → Value v →
      plug E (F.plug (.raise v)) = plug E₁ a → False := by
    intro E F v hE hF hv hq
    obtain ⟨E₀, _, hE₀, ha⟩ := split (E := F :: E) (hE.cons' hF) (Flick.Elab.raise_redex hv) hq
    exact hpe.no_raise .refl E₀ v hE₀ hv ha
  have split_unw : ∀ {E : List Frame} {F : Frame} {p ℓ : Nat} {c : Tm}, OkE E → F.ok →
      plug E (F.plug (.unw p ℓ c)) = plug E₁ a → False := by
    intro E F p ℓ c hE hF hq
    obtain ⟨E₀, _, hE₀, ha⟩ :=
      split (E := F :: E) (hE.cons' hF) (Flick.Elab.unw_redex p ℓ c) hq
    exact hpe.no_unw .refl E₀ p ℓ c hE₀ ha
  generalize hq : plug E₁ a = q at hs
  cases hs with
  | pure hE hh =>
    obtain ⟨E₀, rfl, hE₀, rfl⟩ := split hE hh.redex hq.symm
    exact ⟨rfl, rfl, rfl, _, .head hE₀ hh, plug_append _ _ _⟩
  | glob hE hg =>
    obtain ⟨E₀, rfl, hE₀, rfl⟩ := split hE (glob_redex _) hq.symm
    exact ⟨rfl, rfl, rfl, _, .glob hE₀ hg, plug_append _ _ _⟩
  | rt hE hh =>
    rcases hh.redex' with hr | ⟨F, v, hF, hv, rfl⟩ | ⟨F, p, ℓ, c, hF, rfl⟩
    · obtain ⟨E₀, -, hE₀, rfl⟩ := split hE hr hq.symm
      have := (hpe.step_pure .refl (.rt hE₀ hh)).1
      cases this
    · exact (split_raise hE hF hv hq.symm).elim
    · exact (split_unw hE hF hq.symm).elim
  | addFin hE hg hl hv =>
    obtain ⟨E₀, -, hE₀, rfl⟩ := split hE (Flick.Elab.fin_redex (.inl rfl) hv) hq.symm
    have := (hpe.step_pure .refl (.addFin (μ := μ) hE₀ hg hl hv)).1; cases this
  | spawn hE hg hl hv =>
    obtain ⟨E₀, -, hE₀, rfl⟩ := split hE (Flick.Elab.fin_redex (.inr rfl) hv) hq.symm
    have := (hpe.step_pure .refl (.spawn (μ := μ) hE₀ hg hl hv)).1; cases this
  | performRoot hE hh hr hf hv =>
    obtain ⟨E₀, -, hE₀, ht⟩ := split hE (Flick.Elab.perform_redex hv) hq.symm
    exact (hpe.no_perform .refl E₀ _ _ _ hE₀ hv ht).elim
  | raise hE hF _ _ _ hv => exact (split_raise hE hF hv hq.symm).elim
  | unw hE hF => exact (split_unw hE hF hq.symm).elim
  | performAbort hE hEi _ _ hv | performTail hE hEi _ _ hv | performCtl hE hEi _ _ hv =>
    obtain ⟨E₀, -, hE₀, ht⟩ := split (hEi.append' (hE.cons' (F := .hwith _ _ _ _ _) trivial))
      (Flick.Elab.perform_redex hv) ((plug_append _ (.hwith _ _ _ _ _ :: _) _).trans hq.symm)
    exact (hpe.no_perform .refl E₀ _ _ _ hE₀ hv ht).elim
  | performKept hE hEi _ _ hv _ =>
    obtain ⟨E₀, -, hE₀, ht⟩ := split (hEi.append' (hE.cons' (F := .hkeep _ _ _ _) trivial))
      (Flick.Elab.perform_redex hv) ((plug_append _ (.hkeep _ _ _ _ :: _) _).trans hq.symm)
    exact (hpe.no_perform .refl E₀ _ _ _ hE₀ hv ht).elim
  | resume hE hA _ _ _ hu =>
    obtain ⟨E₀, -, hE₀, ht⟩ :=
      split (hA.append' (hE.cons' (F := .hctlA _ _ _ _ _ _ _ _) trivial))
        (Flick.Elab.kont_redex hu) ((plug_append _ (.hctlA _ _ _ _ _ _ _ _ :: _) _).trans hq.symm)
    exact (hpe.no_kont .refl E₀ _ _ _ hE₀ hu ht).elim

end Flick.Equiv
