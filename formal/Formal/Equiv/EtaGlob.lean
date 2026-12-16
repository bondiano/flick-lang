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
  simp only [Tm.inl, ite_eq_left] at hc'
  exact eta (f := v) (.inr hv) hsv root _ _ (by rw [hcv.rename]; exact hc') (p₁.inl s₁ hgv hv)
    (p₂.inl s₂ hgv hv) o

/-- **Eta-reduction of a partial application of a global**: `fun x -> g a x` and `g a` are
contextually equivalent when `a` is a value and every typed root gives `g` a function of two
parameters as its body, `λ y. λ x. b`. Making `g a` unfolds the global and runs one β-step, both
pure, to the λ `(λ x. b)[a]` (`Sim.betaA`, `Sim.betaC`); its expansion is related to that λ by the
bodies (`Sim.etaRA`, `Sim.etaRC`). -/
theorem eta_glob_app {S : Sig} {g : Nat} {a : Tm} (ha : Value a) (hs : a.Src)
    (hg : ∀ root, RootTy S root → ∃ b, root.glob g = some (.lam (.lam b))) :
    CtxEquiv S (.lam (.app (.app (.glob g) (a.rename (· + 1))) (.var 0))) (.app (.glob g) a) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨b, hgb⟩ := hg root p₁.1
  have hsV : (Tm.lam (.lam b)).Src := p₁.2.1.2 g _ hgb
  have hcV := p₁.glob_closed hgb
  have s₁ : C₁.Src := hc.symm.src
    (show Tm.Src (.lam (.app (.app (.glob g) (a.rename (· + 1))) (.var 0))) from
      ⟨⟨trivial, hs.rename _⟩, trivial⟩)
  have s₂ : C₂.Src := hc.src ⟨trivial, hs⟩
  rw [Ends.inl p₁ s₁ hgb .lam, Ends.inl p₂ s₂ hgb .lam]
  have hc' := hc.inl (g := g) hsV
  simp only [Tm.inl, ite_eq_left, Tm.inl_rename hcV] at hc'
  have ha' : Value (a.inl g (.lam (.lam b))) := homo_inl.value ha
  have hsa' := Tm.Src.inl (g := g) hsV hs
  have hsb : b.Src := hsV
  have hfr : (Tm.app (.lam (.lam b)) (a.inl g (.lam (.lam b)))).rename (· + 1) =
      .app (.lam (.lam b)) ((a.inl g (.lam (.lam b))).rename (· + 1)) := by
    show Tm.app ((Tm.lam (.lam b)).rename (· + 1)) _ = _
    rw [hcV.rename]
  have hsub := SubR.inst (W := World.empty root True True)
    (.cons ((Sim.refl hsa' .any (by decide)).sub ha' ha') .nil)
  have hbb := (Sim.refl hsb .any (by decide)).subst _ _ (hsub.lift 1)
  have hnb := Tm.NoIns.subst hsb.noIns (hsub.lift 1).noIns
  have hA : ∀ {x : Pos}, Sim (World.empty root True True) x
      (.lam (.app (.app (.lam (.lam b)) ((a.inl g (.lam (.lam b))).rename (· + 1))) (.var 0)))
      (.app (.lam (.lam b)) (a.inl g (.lam (.lam b)))) :=
    .betaC trivial trivial (.inr ha') .lam (show Tm.Src (.lam b) from hsb).noIns hsa'.noIns
      (.etaRA trivial trivial (.inr ha') rfl (by rw [hfr]) hbb hnb) .lam
  have hC : ∀ {x : Pos}, Sim (World.empty root True True) x
      (.app (.lam (.lam b)) (a.inl g (.lam (.lam b))))
      (.lam (.app (.app (.lam (.lam b)) ((a.inl g (.lam (.lam b))).rename (· + 1))) (.var 0))) :=
    .betaA trivial trivial (.inr ha') .lam
      (.etaRC trivial trivial (.inr ha') rfl (by rw [hfr]) hbb hsb.noIns hsa'.noIns) .lam
  have q₁ := p₁.inl s₁ hgb .lam
  have q₂ := p₂.inl s₂ hgb .lam
  have t₁ := Tm.Src.inl (g := g) hsV s₁
  have t₂ := Tm.Src.inl (g := g) hsV s₂
  exact ⟨Ends.sim (hc'.sim_of (fun _ _ _ => hA) ⟨hsV, hsa'⟩ (by decide) q₁.noLzTop q₂.noLzTop) q₁ q₂
      t₁.noSettle t₂.noSettle,
    Ends.sim (hc'.symm.sim_of (fun _ _ _ => hC)
      (show Tm.Src (.lam (.app (.app (.lam (.lam b)) ((a.inl g (.lam (.lam b))).rename (· + 1)))
        (.var 0))) from ⟨⟨hsV, hsa'.rename _⟩, trivial⟩) (by decide) q₂.noLzTop q₁.noLzTop) q₂ q₁
      t₂.noSettle t₁.noSettle⟩

end Flick.Equiv
