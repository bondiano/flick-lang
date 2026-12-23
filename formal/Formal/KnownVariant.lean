import Formal.Shapes
import Formal.SpineMatch

/-!
# Coverage of a known constructor

A source refinement restricts the outer constructor. Its fields still
range over every shape at the subject type. At the point of matching a
value, this is enough for the existing runtime coverage premise.
-/
namespace Flick

variable {S : Sig} {t : Ty} {K : Name} {ps : List Pat}

/-- The unguarded patterns must cover every possible payload of `K`. -/
def ExhVariant (S : Sig) (t : Ty) (K : Name) (ps : List Pat) : Prop :=
  ∀ v, Shp S true t v → v.head = .ctor K → ∃ p ∈ ps, (matchP p v).isSome

theorem ExhVariant.covers {Ψ Θ Γ v φ}
    (hex : ExhVariant S t K ps) (ht : Typ S Ψ Θ Γ v (.ex t φ))
    (hv : Value v) (head : v.head = .ctor K) : Covers S t ps v :=
  Or.inr ⟨hv, hex v (ht.shape hv rfl).1 head⟩

/-- Inside a selected arm the outer pattern establishes the head of the
same value, independently of any bindings made for its fields. -/
theorem ExhVariant.inArm {Ψ Θ Γ v φ qs δ}
    (hex : ExhVariant S t K ps) (ht : Typ S Ψ Θ Γ v (.ex t φ))
    (hv : Value v) (hm : matchP (Pat.spine K qs) v = some δ) : Covers S t ps v :=
  hex.covers ht hv (matchP_spine_head hm)

end Flick
