import Formal.Equiv.Inline

/-!
# Contextual equivalence: eta-reduction of a global

`fun x -> f x` and `f` for `f` a top-level function, `glob g` in the core (core.md §2.6): the
reference T097 writes most. A global is no value, it steps to its body; when the body is a value,
inlining it keeps what a program ends with (`Ends.inl`), and eta-reduction of the body, a value,
is `eta`.
-/

namespace Flick.Equiv

/-- **Eta-reduction of a global**: `fun x -> g x` and `g` are contextually equivalent when every
typed root gives `g` a value as its body, a function definition. A body that is no value runs when
the global is named, and may diverge (`PureEval`), while `fun x -> g x` is made at once. -/
theorem eta_glob {S : Sig} {g : Nat}
    (hg : ∀ root, RootTy S root → ∃ v, root.glob g = some v ∧ Value v) :
    CtxEquiv S (.lam (.app (.glob g) (.var 0))) (.glob g) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨v, hgv, hv⟩ := hg root p₁.1
  have hsv : v.Src := p₁.2.1.2 g v hgv
  have hcv := p₁.glob_closed hgv
  have s₁ : C₁.Src := hc.symm.src (show Tm.Src (.lam (.app (.glob g) (.var 0))) from ⟨trivial, trivial⟩)
  have s₂ : C₂.Src := hc.src trivial
  rw [Ends.inl p₁ s₁ hgv hv, Ends.inl p₂ s₂ hgv hv]
  have hc' := hc.inl (g := g) hsv
  simp only [Tm.inl, if_pos] at hc'
  exact eta (f := v) (.inr hv) hsv root _ _ (by rw [hcv.rename]; exact hc') (p₁.inl s₁ hgv hv)
    (p₂.inl s₂ hgv hv) o

end Flick.Equiv
