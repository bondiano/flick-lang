prelude
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas
import Spec
import Proof.Bits

/-! The bit operations of the value functions as arithmetic, and why the encoding is reversible. -/

namespace Proof.Arith

theorem p32 : (2 : Nat) ^ 32 = 4294967296 := rfl
theorem p42 : (2 : Nat) ^ 42 = 4398046511104 := rfl
theorem p46 : (2 : Nat) ^ 46 = 70368744177664 := rfl
theorem p50 : (2 : Nat) ^ 50 = 1125899906842624 := rfl
theorem p64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

/-- `a ||| b` is `a + b` when `b` fits below a power of two that divides `a`. -/
theorem or_add {a b : Nat} (k : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b :=
  Bits.or_add ha hb

/-! ## Reading a word -/

theorem and_tagMask {w : Nat} (hw : w < 2 ^ 64) :
    w &&& 18445618173802708992 = w / 1125899906842624 * 1125899906842624 := by
  have h : w &&& (16383 * 2 ^ 50) = (w / 2 ^ 50 &&& 16383) * 2 ^ 50 := Bits.and_high
  have l : w / 2 ^ 50 &&& 16383 = w / 2 ^ 50 % 2 ^ 14 := Bits.and_low _ 14
  rw [l, p50] at h
  rw [p64] at hw
  have : w / 1125899906842624 % 2 ^ 14 = w / 1125899906842624 := Nat.mod_eq_of_lt (by
    show w / 1125899906842624 < 16384; omega)
  rw [this] at h
  exact h

theorem is_tagged {w : Nat} (hw : w < 2 ^ 64) :
    (w &&& 18445618173802708992 == 18445618173802708992) = Spec.isTagged w := by
  rw [and_tagMask hw, p64] at *
  unfold Spec.isTagged Spec.tagMask
  cases h : (w / 1125899906842624 * 1125899906842624 == 18445618173802708992)
  · have := Nat.ne_of_beq_eq_false h
    exact (decide_eq_false (by omega)).symm
  · have := Nat.eq_of_beq_eq_true h
    exact (decide_eq_true (by omega)).symm

theorem not_tagged {w : Nat} (hw : w < 2 ^ 64) :
    (w &&& 18445618173802708992 != 18445618173802708992) = !Spec.isTagged w := by
  show (!(w &&& 18445618173802708992 == 18445618173802708992)) = _
  rw [is_tagged hw]

theorem tag_of (w : Nat) : w / 2 ^ 46 &&& 15 = Spec.tagOf w := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Bits.and_low, p46]; rfl

theorem payload_of (w : Nat) : w &&& 70368744177663 = Spec.payloadOf w := by
  rw [show (70368744177663 : Nat) = 2 ^ 46 - 1 from rfl, Bits.and_low, p46]; rfl

theorem payload32_of (w : Nat) : (w &&& 4294967295) % 2 ^ 32 = Spec.payload32Of w := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Bits.and_low, Nat.mod_mod, p32]; rfl

theorem subtag_of (w : Nat) : (w / 2 ^ 32 &&& 16383) % 2 ^ 32 = Spec.subtagOf w := by
  rw [show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Bits.and_low, p32]
  unfold Spec.subtagOf Spec.two32; omega

theorem nominal_inner (w : Nat) : w / 2 ^ 42 &&& 15 = Spec.nominalInnerOf w := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Bits.and_low, p42]; rfl

theorem nominal_id (w : Nat) : (w / 2 ^ 32 &&& 1023) % 2 ^ 32 = Spec.nominalIdOf w := by
  rw [show (1023 : Nat) = 2 ^ 10 - 1 from rfl, Bits.and_low, p32]
  unfold Spec.nominalIdOf Spec.two32; omega

/-! ## Building a word -/

/-- A tag constant or'ed with a payload below 2^32. -/
theorem tagged_low {c t x : Nat} (hc : c = Spec.tagged t 0) (hx : x < 2 ^ 32) :
    c ||| x = Spec.tagged t x := by
  subst hc
  unfold Spec.tagged Spec.tagMask Spec.two46 at *
  rw [p32] at hx
  rw [or_add 46 (by rw [p46]; omega) (by rw [p46]; omega)]
  omega

theorem tagged_bits {t q : Nat} :
    (18445618173802708992 ||| (t &&& 15) * 2 ^ 46 % 2 ^ 64) ||| (q &&& 70368744177663) =
      Spec.tagged t q := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Bits.and_low,
    show (70368744177663 : Nat) = 2 ^ 46 - 1 from rfl, Bits.and_low, p46, p64]
  have m : t % 2 ^ 4 * 70368744177664 % 18446744073709551616 = t % 2 ^ 4 * 70368744177664 := by
    omega
  have o1 : 18445618173802708992 ||| t % 2 ^ 4 * 70368744177664 =
      18445618173802708992 + t % 2 ^ 4 * 70368744177664 :=
    or_add 50 (by rw [p50]) (by rw [p50]; omega)
  have o2 : (18445618173802708992 + t % 2 ^ 4 * 70368744177664) ||| q % 70368744177664 =
      18445618173802708992 + t % 2 ^ 4 * 70368744177664 + q % 70368744177664 :=
    or_add 46 (by rw [p46]; omega) (by rw [p46]; omega)
  rw [m, o1, o2]
  unfold Spec.tagged Spec.tagMask Spec.two46; omega

theorem static_closure {code tid : Nat} (hc : code < 2 ^ 32) :
    (18445899648779419648 ||| (tid &&& 16383) * 2 ^ 32 % 2 ^ 64) ||| code =
      Spec.tagged 4 (tid % 16384 * Spec.two32 + code) := by
  rw [show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Bits.and_low, p32, p64] at *
  have m : tid % 2 ^ 14 * 4294967296 % 18446744073709551616 = tid % 2 ^ 14 * 4294967296 := by
    omega
  have o1 : 18445899648779419648 ||| tid % 2 ^ 14 * 4294967296 =
      18445899648779419648 + tid % 2 ^ 14 * 4294967296 :=
    or_add 46 (by rw [p46]) (by rw [p46]; omega)
  have o2 : (18445899648779419648 + tid % 2 ^ 14 * 4294967296) ||| code =
      18445899648779419648 + tid % 2 ^ 14 * 4294967296 + code :=
    or_add 32 (by rw [p32]; omega) (by rw [p32]; omega)
  rw [m, o1, o2]
  unfold Spec.tagged Spec.tagMask Spec.two46 Spec.two32; omega

theorem small_num {sub bits : Nat} (hs : sub < 16384) (hb : bits < 2 ^ 32) :
    (18446110755011952640 ||| sub * 2 ^ 32 % 2 ^ 64) ||| bits =
      Spec.tagged 7 (sub * Spec.two32 + bits) := by
  rw [p32, p64] at *
  have m : sub * 4294967296 % 18446744073709551616 = sub * 4294967296 := by omega
  have o1 : 18446110755011952640 ||| sub * 4294967296 = 18446110755011952640 + sub * 4294967296 :=
    or_add 46 (by rw [p46]) (by rw [p46]; omega)
  have o2 : (18446110755011952640 + sub * 4294967296) ||| bits =
      18446110755011952640 + sub * 4294967296 + bits :=
    or_add 32 (by rw [p32]; omega) (by rw [p32]; omega)
  rw [m, o1, o2]
  unfold Spec.tagged Spec.tagMask Spec.two46 Spec.two32; omega

theorem nominal {i n q : Nat} (hq : q < 2 ^ 32) :
    ((18446181123756130304 ||| (i &&& 15) * 2 ^ 42 % 2 ^ 64) |||
      (n &&& 1023) * 2 ^ 32 % 2 ^ 64) ||| q = Spec.nominal i n q := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Bits.and_low,
    show (1023 : Nat) = 2 ^ 10 - 1 from rfl, Bits.and_low,
    show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 10 = 1024 from rfl, p42, p32, p64] at *
  have m1 : i % 16 * 4398046511104 % 18446744073709551616 = i % 16 * 4398046511104 := by omega
  have m2 : n % 1024 * 4294967296 % 18446744073709551616 = n % 1024 * 4294967296 :=
    Nat.mod_eq_of_lt (by have := Nat.mod_lt n (show 1024 > 0 by decide); omega)
  have o1 : 18446181123756130304 ||| i % 16 * 4398046511104 =
      18446181123756130304 + i % 16 * 4398046511104 :=
    or_add 46 (by rw [p46]) (by rw [p46]; omega)
  have o2 : (18446181123756130304 + i % 16 * 4398046511104) ||| n % 1024 * 4294967296 =
      18446181123756130304 + i % 16 * 4398046511104 + n % 1024 * 4294967296 :=
    or_add 42 (by rw [p42]; omega) (by rw [p42]; omega)
  have o3 : (18446181123756130304 + i % 16 * 4398046511104 + n % 1024 * 4294967296) ||| q =
      18446181123756130304 + i % 16 * 4398046511104 + n % 1024 * 4294967296 + q :=
    or_add 32 (by rw [p32]; omega) (by rw [p32]; omega)
  rw [m1, m2, o1, o2, o3]
  unfold Spec.nominal Spec.tagged Spec.tagMask Spec.two46 Spec.two42 Spec.two32; omega

/-! ## The encoding is reversible -/

theorem wrap32 (n : Int) : Flick.FixedWidth.wrap 32 true n =
    if n % 4294967296 < 2147483648 then n % 4294967296 else n % 4294967296 - 4294967296 := by
  unfold Flick.FixedWidth.wrap
  rfl

theorem reversible : Spec.Reversible := by
  refine ⟨fun t p => ?_, fun i id p => ?_, fun v hv => ?_, fun w hw h => ?_⟩
  · unfold Spec.isTagged Spec.tagOf Spec.payloadOf Spec.tagged Spec.tagMask Spec.two46 Spec.two64
    refine ⟨by omega, decide_eq_true (by omega), by omega, by omega⟩
  · unfold Spec.tagOf Spec.nominalInnerOf Spec.nominalIdOf Spec.payload32Of Spec.nominal
      Spec.tagged Spec.tagMask Spec.two46 Spec.two42 Spec.two32
    refine ⟨by omega, by omega, by omega, by omega⟩
  · unfold Spec.payload32Of Spec.tagged Spec.tagMask Spec.two46 Spec.two32 Spec.intBits
    unfold Spec.IsI32 at hv
    rw [wrap32]
    split <;> omega
  · unfold Spec.isTagged Spec.tagMask Spec.two64 at *
    cases hd : decide (18445618173802708992 ≤ w)
    · exact Nat.lt_of_not_le (of_decide_eq_false hd)
    · rw [hd] at h; cases h

end Proof.Arith
