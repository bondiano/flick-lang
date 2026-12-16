/-!
# Type-level numbers and symbols (`docs/formal/type-level.md`)

The specification of the primitives on type-level indices that the checker
reduces:

- A symbol is a list of Unicode scalars, kept as written. `Symbol.Uncons`
  takes the first scalar off, and `Symbol.Cons` puts one in front: each
  undoes the other, and taking a symbol apart and back gives it whole.
- A number is an exact integer within 128 bits. A result past them is a
  resource limit, not a wrapped value.
- `Nat` subtraction is defined only when it stays a natural number.
- `/` and `%` are Euclidean: the remainder is at least `0` and below the
  divisor's magnitude, and a zero divisor is outside their domain.

These theorems prove properties of the specification, not of the Rust
compiler or the reference model, which test the same laws on their own.
-/

namespace Flick.TypeLiterals

/-- `Symbol.Uncons`: the first scalar and the rest, `none` for `""`. -/
def uncons : List Char → Option (Char × List Char)
  | [] => none
  | c :: rest => some (c, rest)

/-- `Symbol.Cons`: one scalar in front of a symbol. -/
def cons (c : Char) (s : List Char) : List Char := c :: s

theorem uncons_nil : uncons [] = none := rfl

theorem uncons_cons (c : Char) (s : List Char) : uncons (cons c s) = some (c, s) := rfl

theorem cons_of_uncons {s rest : List Char} {c : Char} (h : uncons s = some (c, rest)) :
    cons c rest = s := by
  cases s with
  | nil => cases h
  | cons d t =>
    simp only [uncons, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- One step apart and back together. -/
def rebuild (s : List Char) : List Char :=
  match uncons s with
  | none => []
  | some (c, rest) => cons c rest

theorem rebuild_id (s : List Char) : rebuild s = s := by
  cases s <;> rfl

/-- What a type-level number may be: from `-2^127` to `2^127 - 1`. -/
def inRange (n : Int) : Prop := -(2 : Int) ^ 127 ≤ n ∧ n < (2 : Int) ^ 127

instance (n : Int) : Decidable (inRange n) := by
  unfold inRange
  infer_instance

/-- The value of an exact computation, or `none` past the resource limit. -/
def exact (n : Int) : Option Int := if inRange n then some n else none

theorem exact_some {n : Int} (h : inRange n) : exact n = some n := by
  simp [exact, h]

theorem exact_eq {n m : Int} (h : exact n = some m) : m = n ∧ inRange n := by
  unfold exact at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · cases h

/-- `a - b` of `Nat`s: defined only when it stays a natural number. -/
def natSub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none

theorem natSub_below {a b : Nat} (h : a < b) : natSub a b = none := by
  unfold natSub
  rw [ite_eq_right (by omega)]

theorem natSub_add {a b c : Nat} (h : natSub a b = some c) : c + b = a := by
  unfold natSub at h
  split at h
  · cases h
    omega
  · cases h

/-- Euclidean `/` and `%` together, outside their domain at a zero divisor. -/
def divRem (a b : Int) : Option (Int × Int) := if b = 0 then none else some (a / b, a % b)

theorem divRem_zero (a : Int) : divRem a 0 = none := by
  simp [divRem]

theorem divRem_law {a b q r : Int} (h : divRem a b = some (q, r)) :
    b * q + r = a ∧ 0 ≤ r ∧ r < b.natAbs := by
  unfold divRem at h
  split at h
  · cases h
  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Int.mul_ediv_add_emod a b, Int.emod_nonneg a hb, Int.emod_lt a hb⟩

end Flick.TypeLiterals
