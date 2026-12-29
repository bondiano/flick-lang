import FlickScalar
import Spec

/-! `Int` arithmetic is the numeric policy, for every two `i32`s. -/

open Aeneas Aeneas.Std Result Flick.FixedWidth

namespace flick_scalar.numeric

theorem wrap_eq_bmod (n : Int) : wrap 32 true n = Int.bmod n (2 ^ 32) := by
  unfold wrap Int.bmod
  simp only [ite_true]
  split <;> split <;> omega

theorem wrap_id {n : Int} (h : Spec.IsI32 n) : wrap 32 true n = n := by
  unfold Spec.IsI32 at h
  unfold wrap
  simp only [ite_true]
  split <;> omega

theorem isI32 (a : Std.I32) : Spec.IsI32 a.val := by
  unfold Spec.IsI32
  scalar_tac

@[step]
theorem int_add_spec (a b : Std.I32) :
    int_add a b ⦃ r => r.val = wrap 32 true (a.val + b.val) ⦄ := by
  simp [int_add, wrap_eq_bmod]

@[step]
theorem int_sub_spec (a b : Std.I32) :
    int_sub a b ⦃ r => r.val = wrap 32 true (a.val - b.val) ⦄ := by
  simp [int_sub, wrap_eq_bmod]

@[step]
theorem int_mul_spec (a b : Std.I32) :
    int_mul a b ⦃ r => r.val = wrap 32 true (a.val * b.val) ⦄ := by
  simp [int_mul, wrap_eq_bmod]

@[step]
theorem int_div_spec (a b : Std.I32) :
    int_div a b ⦃ r => r.val = safeDiv 32 true a.val b.val ⦄ := by
  unfold int_div safeDiv
  split
  · simp_all
  · split
    · step*
      simp_all [wrap_eq_bmod]
    · step*
      rw [ite_eq_right (by scalar_tac), ← r_post, wrap_id (isI32 r)]

@[step]
theorem int_rem_spec (a b : Std.I32) :
    int_rem a b ⦃ r => r.val = safeRem 32 true a.val b.val ⦄ := by
  unfold int_rem safeRem
  split
  · simp_all
  · split
    · simp_all [wrap]
    · step*
      rw [ite_eq_right (by scalar_tac), ← r_post, wrap_id (isI32 r)]

end flick_scalar.numeric
