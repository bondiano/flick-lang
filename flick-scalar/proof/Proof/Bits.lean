import FlickScalar

/-! Masks, and `|||` of fields that do not overlap, as arithmetic on naturals. -/

open Aeneas Aeneas.Std

namespace Bits

theorem or_add {a b : Nat} (k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  have h := Nat.two_pow_add_eq_or_of_lt hb (a / 2 ^ k)
  have e : 2 ^ k * (a / 2 ^ k) = a := by
    have := Nat.div_add_mod a (2 ^ k)
    omega
  rw [e] at h
  exact h.symm

theorem or_add₃ {a b c : Nat} (j k : Nat) (ha : a % 2 ^ j = 0) (hb : b < 2 ^ j)
    (hab : (a + b) % 2 ^ k = 0) (hc : c < 2 ^ k) : a ||| b ||| c = a + b + c := by
  rw [or_add j ha hb, or_add k hab hc]

theorem or_add₄ {a b c d : Nat} (i j k : Nat) (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i)
    (hab : (a + b) % 2 ^ j = 0) (hc : c < 2 ^ j)
    (habc : (a + b + c) % 2 ^ k = 0) (hd : d < 2 ^ k) : a ||| b ||| c ||| d = a + b + c + d := by
  rw [or_add₃ i j ha hb hab hc, or_add k habc hd]

/-! The same with the lower field first. -/

theorem or_up {a b : Nat} (k : Nat) (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = a + b := by
  rw [Nat.or_comm, or_add k hb ha, Nat.add_comm]

theorem or_up₃ {a b c : Nat} (j k : Nat) (ha : a < 2 ^ j) (hb : b % 2 ^ j = 0)
    (hab : a + b < 2 ^ k) (hc : c % 2 ^ k = 0) : a ||| b ||| c = a + b + c := by
  rw [or_up j ha hb, or_up k hab hc]

theorem or_up₄ {a b c d : Nat} (i j k : Nat) (ha : a < 2 ^ i) (hb : b % 2 ^ i = 0)
    (hab : a + b < 2 ^ j) (hc : c % 2 ^ j = 0)
    (habc : a + b + c < 2 ^ k) (hd : d % 2 ^ k = 0) : a ||| b ||| c ||| d = a + b + c + d := by
  rw [or_up₃ i j ha hb hab hc, or_up k habc hd]

theorem and_low (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

theorem and_high {x m k : Nat} : x &&& (m * 2 ^ k) = (x / 2 ^ k &&& m) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_and]
  by_cases h : k ≤ i
  · have e : x.testBit i = (x / 2 ^ k).testBit (i - k) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    simp [h, e]
  · simp [h]

/-! The masks of the crate. -/

theorem and_1 (x : Nat) : x &&& 1 = x % 2 := and_low x 1
theorem and_15 (x : Nat) : x &&& 15 = x % 16 := and_low x 4
theorem and_255 (x : Nat) : x &&& 255 = x % 256 := and_low x 8
theorem and_1023 (x : Nat) : x &&& 1023 = x % 1024 := and_low x 10
theorem and_16383 (x : Nat) : x &&& 16383 = x % 16384 := and_low x 14
theorem and_65535 (x : Nat) : x &&& 65535 = x % 65536 := and_low x 16
theorem and_low32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := and_low x 32
theorem and_low46 (x : Nat) : x &&& 70368744177663 = x % 70368744177664 := and_low x 46

/-- The mask of the bits 50..64 of a word. -/
theorem and_tagMask {w : Nat} (hw : w < 18446744073709551616) :
    w &&& 18445618173802708992 = w / 1125899906842624 * 1125899906842624 := by
  have h := and_high (x := w) (m := 16383) (k := 50)
  rw [and_16383] at h
  exact h.trans (by omega)

theorem u64_size : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]

/-- Runs a function of the crate and states what it returns as arithmetic. -/
macro "word" : tactic => `(tactic| (
  step* <;> simp_all [global_simps, UScalar.cast_val_eq, IScalar.hcast_val_eq, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, u64_size, and_1, and_15, and_255, and_1023, and_16383, and_65535,
    and_low32, and_low46]))

/-- The side conditions of `or_add`. -/
macro "fits" : term => `(by first | scalar_tac | (norm_num; scalar_tac))

end Bits
