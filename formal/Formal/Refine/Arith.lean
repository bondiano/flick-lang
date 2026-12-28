import Formal.FixedWidth

/-!
# Relational Integer Bounds and Overflow-Safe Midpoint Arithmetic (`#2761`)

Proves soundness of the signed 32-bit `Int` arithmetic and difference-bound
rules used by `flick-core/src/types/proofs/rel.rs`:

- Transitivity of integer difference constraints (`x - y ≤ c`).
- Exactness of `wrap 32 true` for representable additions and subtractions.
- Exactness and shrinking bounds of `safeDiv 32 true` by positive constants.
- Overflow-safe midpoint `low + (high - low) / 2` and successor `middle + 1`
  under `0 ≤ low < high ≤ n ≤ 2147483647`.
- Concrete counterexample showing `(low + high) / 2` wraps to `-1` at
  `low = 2147483646, high = 2147483647`.
-/

namespace Flick.Refine

open Flick.FixedWidth

/-- Signed 32-bit wrapping addition (Flick `Int` `+`). -/
def int32Add (a b : Int) : Int := wrap 32 true (a + b)

/-- Signed 32-bit wrapping subtraction (Flick `Int` `-`). -/
def int32Sub (a b : Int) : Int := wrap 32 true (a - b)

/-- Signed 32-bit total truncated division (Flick `Int` `/`). -/
def int32Div (a b : Int) : Int := safeDiv 32 true a b

/-- Overflow-safe Binary Search midpoint in Flick `Int` arithmetic. -/
def safeMidpoint (low high : Int) : Int :=
  int32Add low (int32Div (int32Sub high low) 2)

/-- Difference-constraint transitivity (Floyd-Warshall closure soundness). -/
theorem diff_trans {x y z c₁ c₂ : Int} (h₁ : x - y ≤ c₁) (h₂ : y - z ≤ c₂) :
    x - z ≤ c₁ + c₂ := by
  omega

theorem int32_bounds : minVal 32 true = -2147483648 ∧ maxVal 32 true = 2147483647 := by
  decide

theorem int32Add_exact {a b : Int} (h : inRange 32 true (a + b)) :
    int32Add a b = a + b :=
  wrap_id (w := 32) (by decide) true h

theorem int32Sub_exact {a b : Int} (h : inRange 32 true (a - b)) :
    int32Sub a b = a - b :=
  wrap_id (w := 32) (by decide) true h

theorem int32Div_pos_exact {a k : Int} (ha : inRange 32 true a) (hk : 1 ≤ k) :
    int32Div a k = Int.tdiv a k := by
  have hne : k ≠ 0 := by omega
  simp only [int32Div, safeDiv, hne, ↓reduceIte]
  apply wrap_id (w := 32) (by decide) true
  have hmin : minVal 32 true = -2147483648 := by decide
  have hmax : maxVal 32 true = 2147483647 := by decide
  simp only [inRange, hmin, hmax] at ha ⊢
  by_cases hnonneg : 0 ≤ a
  · have hq0 : 0 ≤ Int.tdiv a k := Int.tdiv_nonneg hnonneg (by omega)
    have hqle : Int.tdiv a k ≤ a := by
      rw [Int.tdiv_eq_ediv_of_nonneg hnonneg]
      exact Int.ediv_le_self k hnonneg
    omega
  · have hpos : 0 ≤ -a := by omega
    have heq : Int.tdiv a k = -Int.tdiv (-a) k := by
      have h := Int.neg_tdiv a k
      omega
    have hq0 : 0 ≤ Int.tdiv (-a) k := Int.tdiv_nonneg hpos (by omega)
    have hqle : Int.tdiv (-a) k ≤ -a := by
      rw [Int.tdiv_eq_ediv_of_nonneg hpos]
      exact Int.ediv_le_self k hpos
    omega

/-- Nonnegative division by `k ≥ 2` stays within `[0, d]`, and strictly below `d` when `d ≥ 1`. -/
theorem tdiv_nonneg_bounds {d k : Int} (hd : 0 ≤ d) (hk : 2 ≤ k) :
    0 ≤ Int.tdiv d k ∧ Int.tdiv d k ≤ d ∧ (1 ≤ d → Int.tdiv d k < d) := by
  have h0 : 0 ≤ Int.tdiv d k := Int.tdiv_nonneg hd (by omega)
  have hed : Int.tdiv d k = d / k := Int.tdiv_eq_ediv_of_nonneg hd
  have hmul : k * (d / k) ≤ d := by
    have hmod : 0 ≤ d % k := Int.emod_nonneg d (by omega)
    have hdiv := Int.mul_ediv_add_emod d k
    omega
  refine ⟨h0, ?_, ?_⟩
  · rw [hed]
    have : 2 * (d / k) ≤ k * (d / k) := Int.mul_le_mul_of_nonneg_right hk (by omega)
    omega
  · intro h1
    rw [hed]
    have : 2 * (d / k) ≤ k * (d / k) := Int.mul_le_mul_of_nonneg_right hk (by omega)
    omega

/-- Difference-bounded addition: if `d = high - low` fits in `Int` and `offset - d ≤ c_hi`,
then `low + offset = high + (offset - d)` fits in `Int` whenever the derived bounds lie in
`[minVal, maxVal]`. -/
theorem diff_bounded_add_exact {low high offset c_hi : Int}
    (hdiff : offset - (high - low) ≤ c_hi)
    (hlo : minVal 32 true ≤ low + offset)
    (hhi : high + c_hi ≤ maxVal 32 true) :
    int32Add low offset = low + offset ∧ int32Add low offset ≤ high + c_hi := by
  have hrange : inRange 32 true (low + offset) := ⟨hlo, by omega⟩
  have heq := int32Add_exact hrange
  exact ⟨heq, by omega⟩

/-- **Safe midpoint and successor bounds.** From `0 ≤ low < high ≤ n ≤ 2147483647`, every
intermediate signed 32-bit operation in `low + (high - low) / 2` and `middle + 1` is exact
(no wrapping), yielding `0 ≤ low ≤ middle < high ≤ n` and `0 ≤ middle + 1 ≤ high`. -/
theorem safeMidpoint_bounds {low high n : Int}
    (hlow0 : 0 ≤ low) (hlt : low < high) (hhigh : high ≤ n) (hn : n ≤ maxVal 32 true) :
    let d := int32Sub high low
    let half := int32Div d 2
    let mid := safeMidpoint low high
    let next := int32Add mid 1
    d = high - low ∧
    half = Int.tdiv (high - low) 2 ∧
    mid = low + Int.tdiv (high - low) 2 ∧
    0 ≤ low ∧ low ≤ mid ∧ mid < high ∧ high ≤ n ∧
    next = mid + 1 ∧ 0 ≤ next ∧ next ≤ high := by
  have hmin : minVal 32 true = -2147483648 := by decide
  have hmax : maxVal 32 true = 2147483647 := by decide
  have hsub_range : inRange 32 true (high - low) := by
    simp only [inRange, hmin, hmax] at hn ⊢; omega
  have hsub : int32Sub high low = high - low := int32Sub_exact hsub_range
  have hdiv : int32Div (int32Sub high low) 2 = Int.tdiv (high - low) 2 := by
    rw [hsub]
    exact int32Div_pos_exact hsub_range (by omega)
  have ⟨hq0, _, hqlt⟩ := tdiv_nonneg_bounds (d := high - low) (k := 2) (by omega) (by omega)
  have hq_strict : Int.tdiv (high - low) 2 < high - low := hqlt (by omega)
  have hmid_range : inRange 32 true (low + Int.tdiv (high - low) 2) := by
    simp only [inRange, hmin, hmax] at hn ⊢; omega
  have hmid : safeMidpoint low high = low + Int.tdiv (high - low) 2 := by
    unfold safeMidpoint
    rw [hdiv]
    exact int32Add_exact hmid_range
  have hnext_range : inRange 32 true (safeMidpoint low high + 1) := by
    simp only [inRange, hmin, hmax] at hn ⊢; omega
  have hnext : int32Add (safeMidpoint low high) 1 = safeMidpoint low high + 1 :=
    int32Add_exact hnext_range
  refine ⟨hsub, hdiv, hmid, hlow0, ?_, ?_, hhigh, hnext, ?_, ?_⟩ <;> omega

/-- Counterexample: at `low = 2147483646, high = 2147483647`, the naive `(low + high) / 2`
wraps in signed 32-bit `Int` and produces `-1`. -/
theorem wrapping_midpoint_counterexample :
    int32Div (int32Add 2147483646 2147483647) 2 = -1 := by
  decide

/-- At the same extreme interval `[2147483646, 2147483647)`, `safeMidpoint` yields `2147483646`
and `middle + 1` yields `2147483647` without wrapping. -/
theorem safe_midpoint_at_int_max :
    safeMidpoint 2147483646 2147483647 = 2147483646 ∧
    int32Add (safeMidpoint 2147483646 2147483647) 1 = 2147483647 := by
  decide

end Flick.Refine
