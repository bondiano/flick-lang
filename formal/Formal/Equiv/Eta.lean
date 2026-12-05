import Formal.Equiv.Context

/-!
# Contextual equivalence: eta-reduction

`fun x -> f x` and `f` are contextually equivalent when making `f` runs nothing: `f` is a
variable or a value of the core. This is the equivalence of a safe reference and of a partial
application that T097 writes (`Formal/Elab/Canonical.lean`): a reference names a variable or a
value, and a partial application of a constructor or a constant to values is a value
(`Value.ctorApp`, `Value.constApp`).

The pairs of eta (`Sim.etaA`, `Sim.etaC`) relate the expansion of a head to the head, anywhere.
When the expansion is applied, its β-step has no step to answer it on the other side: the run
of the expansion stutters, which a world with `B` allows, and the other side strips the
expansions it applies (`RJ.unEta`). Typing keeps an expansion away from where a pattern or an
operation would tell it from its head (`Tm.EtaInv`, `Typ.etaInv`).

A global is not a value of the core: `.glob g` steps to its body, so its expansion is not
covered here.
-/

namespace Flick.Equiv

/-- The expansion of a head is related to the head wherever it stands, both ways. -/
theorem eta_hole {root : Roots} {f : Tm} (hf : (∃ j, f = .var j) ∨ Value f) (hs : f.Src)
    {x : Pos} : Sim (World.empty root True True) x (.lam (.app (f.rename (· + 1)) (.var 0))) f ∧
      Sim (World.empty root True True) x f (.lam (.app (f.rename (· + 1)) (.var 0))) :=
  ⟨.etaA trivial trivial rfl hf hf (Sim.refl hs _ (by decide)) hs.noIns,
    .etaC trivial trivial rfl hf hf (Sim.refl hs _ (by decide)) hs.noIns⟩

/-- **Eta-reduction**: a function that applies a variable or a value of the core to its argument
is contextually equivalent to it. -/
theorem eta {S : Sig} {f : Tm} (hf : (∃ j, f = .var j) ∨ Value f) (hs : f.Src) :
    CtxEquiv S (.lam (.app (f.rename (· + 1)) (.var 0))) f := by
  have s₁ : (Tm.lam (.app (f.rename (· + 1)) (.var 0))).Src :=
    show _ ∧ True from ⟨hs.rename _, trivial⟩
  intro root _ _ hc p₁ p₂ _
  exact ⟨Ends.sim (hc.sim_of (fun _ _ _ => (eta_hole hf hs).1) hs (by decide) p₁.noLzTop
      p₂.noLzTop) p₁ p₂ (hc.symm.src s₁).noSettle (hc.src hs).noSettle,
    Ends.sim (hc.symm.sim_of (fun _ _ _ => (eta_hole hf hs).2) s₁ (by decide) p₂.noLzTop
      p₁.noLzTop) p₂ p₁ (hc.src hs).noSettle (hc.symm.src s₁).noSettle⟩

end Flick.Equiv
