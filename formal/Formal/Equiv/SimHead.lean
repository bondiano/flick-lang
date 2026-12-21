import Formal.Equiv.CatchUp

/-!
# Contextual equivalence: constants at the head of applied values

A value `c a` is a constant applied once (`Value.constApp`) or a constructor spine. A constant
related to its head, either way round, is that head (`Sim.head_const_r`, `Sim.head_const_l`): so
a lease, `leaseOf` applied once, is related only to a lease.
-/

namespace Flick.Equiv

variable {W : World}

/-- The head of an applied value related to a constant is that constant. -/
theorem Sim.head_const_r {x : Pos} {g u : Tm} {c : Const} (h : Sim W x g (.const c))
    (hv : Value (.app g u)) : g = .const c := by
  cases hv with
  | constApp => cases h <;> first | rfl | simp_all
  | ctorApp _ hh => cases h <;> simp_all [Tm.head]

/-- The head of an applied value related to a constant is that constant, the other way round. -/
theorem Sim.head_const_l {x : Pos} {g u : Tm} {c : Const} (h : Sim W x (.const c) g)
    (hv : Value (.app g u)) : g = .const c := by
  cases hv with
  | constApp => cases h <;> first | rfl | simp_all
  | ctorApp _ hh => cases h <;> simp_all [Tm.head]

end Flick.Equiv
