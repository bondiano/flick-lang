prelude
import Init.Data.Int.DivMod.Basic

/-!
# The fixed-width numeric policy (`docs/backends/numeric-policy.md`)

The definitions every implementation of the fixed-width integer types must
agree with: two's-complement wrapping, total division and remainder, and
masked shift counts. `Formal.FixedWidth` proves their properties.

This is also the specification the VM's scalar code is verified against:
the Anneal specifications in `flick-scalar/proof/` import this module, so it
stays `prelude` with targeted `Init` imports, as Anneal requires of a
specification module.
-/

namespace Flick.FixedWidth

/-- Minimum representable integer for width `w` and signedness `signed`. -/
def minVal (w : Nat) (signed : Bool) : Int :=
  if signed then -((2 : Int) ^ (w - 1)) else 0

/-- Maximum representable integer for width `w` and signedness `signed`. -/
def maxVal (w : Nat) (signed : Bool) : Int :=
  if signed then (2 : Int) ^ (w - 1) - 1 else (2 : Int) ^ w - 1

/-- Representability predicate for a fixed-width integer of width `w`. -/
def inRange (w : Nat) (signed : Bool) (n : Int) : Prop :=
  minVal w signed ≤ n ∧ n ≤ maxVal w signed

/-- Two's-complement wrapping reduction into `[minVal w signed, maxVal w signed]`. -/
def wrap (w : Nat) (signed : Bool) (n : Int) : Int :=
  let m : Int := (2 : Int) ^ w
  let u := n % m
  if signed then
    let half : Int := (2 : Int) ^ (w - 1)
    if u < half then u else u - m
  else
    u

/-- Total wrapping division: division by zero returns `0`; signed `min / -1` wraps to `min`. -/
def safeDiv (w : Nat) (signed : Bool) (a b : Int) : Int :=
  if b = 0 then 0 else wrap w signed (Int.tdiv a b)

/-- Total wrapping remainder: remainder by zero returns `0`; signed `min % -1 = 0`. -/
def safeRem (w : Nat) (signed : Bool) (a b : Int) : Int :=
  if b = 0 then 0 else wrap w signed (Int.tmod a b)

/-- Shift count masked modulo bit-width `w`. -/
def maskShift (w : Nat) (n : Int) : Nat :=
  (n % (w : Int)).toNat

end Flick.FixedWidth
