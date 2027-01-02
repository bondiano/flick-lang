import Proof.Header

/-! The sizes of blocks: `block_size` gives the smallest one that has the words
asked for, and the 16 bits of a header give a size back. -/

open Aeneas Aeneas.Std Result Bits

namespace flick_scalar.header

/-! ## Sizes as numbers -/

/-- The position of a size among all the sizes. -/
def classOf (c : Nat) : Nat :=
  if c ≤ 16 then c - 2 else 2 * Nat.log 2 c + c / 2 ^ (Nat.log 2 c - 1) % 2 + 6

/-- A size as the header has it. -/
def codeOf (c : Nat) : Nat := if c ≤ 32768 then c else 32768 + classOf c

theorem log_double (k : Nat) : Nat.log 2 (2 ^ (k + 1)) = k + 1 := Nat.log_pow (by omega) _

theorem log_halfway {k : Nat} (h : 1 ≤ k) : Nat.log 2 (3 * 2 ^ (k - 1)) = k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.log_eq_iff (by omega)]
  have p : 0 < 2 ^ j := by positivity
  constructor <;> simp only [pow_succ] <;> omega

theorem class_double {k : Nat} (h : 4 ≤ k) : classOf (2 ^ (k + 1)) = 2 * (k + 1) + 6 := by
  have p : 2 ^ 5 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 2 ^ (k + 1) / 2 ^ k = 2 := by
    rw [pow_succ]; exact Nat.mul_div_cancel_left _ (by positivity)
  rw [classOf, ite_eq_right (by omega), log_double, Nat.add_sub_cancel, e]

theorem class_halfway {k : Nat} (h : 4 ≤ k) : classOf (3 * 2 ^ (k - 1)) = 2 * k + 7 := by
  have p : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [classOf, ite_eq_right (by omega), log_halfway (by omega),
    Nat.mul_div_cancel _ (by positivity)]

theorem two_le_size {c : Nat} (h : Spec.IsBlockSize c) : 2 ≤ c := by
  rcases h with h | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact h.1
  · have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
  · have := Nat.one_le_two_pow (n := k - 1); omega

/-! ## Running the functions -/

theorem leading_zeros_val {x : Std.Usize} (h : x.val ≠ 0) :
    (core.num.Usize.leading_zeros x).val + Nat.log 2 x.val + 1 = System.Platform.numBits := by
  have hx : x.val < 2 ^ System.Platform.numBits := x.hBounds
  have hl : Nat.log 2 x.val < System.Platform.numBits := Nat.log_lt_of_lt_pow h hx
  have hb := System.Platform.numBits_eq
  have hz : x.bv ≠ 0 := fun e => h (by simp [UScalar.val, e])
  have hv : x.bv.toNat = x.val := rfl
  simp only [core.num.Usize.leading_zeros, BitVec.leadingZeros, hz, UScalar.val, ite_false]
  rw [hv]
  simp
  omega

/-- Seven bits hold a number of bits, so arithmetic on it never overflows. -/
theorem small_usize {n : Nat} (h : n < 65536) : n ≤ Usize.max := by scalar_tac

@[step]
theorem block_class_spec (c : Std.Usize) (h : 2 ≤ c.val) :
    block_class c ⦃ r => r.val = classOf c.val ⦄ := by
  have hb := System.Platform.numBits_eq
  have hu : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  unfold block_class
  split
  · have h16 : c.val ≤ 16 := by simp_all [global_simps]
    step*
    · simp [global_simps]; omega
    · rw [classOf, ite_eq_left h16, r_post]; simp [global_simps]
  · have h16 : ¬ c.val ≤ 16 := by simp_all [global_simps]
    have L := leading_zeros_val (x := c) (by omega)
    have l4 : 4 ≤ Nat.log 2 c.val := Nat.le_log_of_pow_le (by omega) (by omega)
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    subst i1_post
    step as ⟨i2, i2_post⟩
    step as ⟨log, log_post⟩
    have hlog : log.val = Nat.log 2 c.val := by
      rw [log_post, U32.cast_Usize_val_eq]; omega
    step*
    all_goals simp_all only [UScalar.val_and, Nat.shiftRight_eq_div_pow,
      UScalar.ofNatCore_val_eq, and_1]
    · exact small_usize (by omega)
    · exact small_usize (by omega)
    · exact small_usize (by omega)
    · rw [classOf, ite_eq_right h16]

theorem class_lt {c : Std.Usize} (h : 2 ≤ c.val) : classOf c.val < 32768 := by
  have hb := System.Platform.numBits_eq
  have hx : c.val < 2 ^ System.Platform.numBits := c.hBounds
  have hl : Nat.log 2 c.val < System.Platform.numBits := Nat.log_lt_of_lt_pow (by omega) hx
  unfold classOf
  split <;> omega

@[step]
theorem cap_code_spec (c : Std.Usize) (h : 2 ≤ c.val) :
    cap_code c ⦃ r => r.val = codeOf c.val ∧ codeOf c.val < 65536 ⦄ := by
  have hc := class_lt h
  unfold cap_code codeOf
  split
  · have h15 : c.val ≤ 32768 := by simp_all [global_simps]
    rw [ite_eq_left h15]
    step*
  · have h15 : ¬ c.val ≤ 32768 := by simp_all [global_simps]
    rw [ite_eq_right h15]
    have p : PLAIN_CAP.val = 32768 := by simp [global_simps]
    step*

/-- The second word of the header of a block with `c` words. -/
@[step]
theorem pack_word1_spec (aux : Std.U32) (c : Std.Usize) (info : Std.U16) (h : 2 ≤ c.val) :
    pack_word1 aux c info ⦃ w => w.val = Spec.word1 aux.val (codeOf c.val) info.val ⦄ := by
  unfold pack_word1
  step*
  rw [UScalar.val_or, i4_post, UScalar.val_or, i_post, i3_post, i2_post, i6_post, i5_post,
    U32.cast_U64_val_eq, U16.cast_U64_val_eq, U16.cast_U64_val_eq, i1_post, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, u64_size, or_up₃ 32 48 fits fits fits fits]
  simp only [Spec.word1, Spec.two32]
  scalar_tac

/-- A size above 16 is `2` or `3` times a power of two, and its position says which. -/
theorem size_form {c : Nat} (h : Spec.IsBlockSize c) (h16 : 16 < c) :
    ∃ b e, (b = 2 ∨ b = 3) ∧ 3 ≤ e ∧ c = b * 2 ^ e ∧ classOf c = 2 * e + 6 + b := by
  rcases h with h | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · omega
  · exact ⟨2, k, .inl rfl, by omega, by rw [pow_succ, Nat.mul_comm], by rw [class_double hk]; omega⟩
  · exact ⟨3, k - 1, .inr rfl, by omega, rfl, by rw [class_halfway hk]; omega⟩

/-- The code of a size gives the size back. -/
theorem word1_cap_words_spec (w : Std.U64) (c : Std.Usize) (h : Spec.IsBlockSize c.val)
    (hw : w.val / 4294967296 % 65536 = codeOf c.val) :
    word1_cap_words w ⦃ r => r = c ⦄ := by
  have p : PLAIN_CAP.val = 32768 := by simp [global_simps]
  unfold word1_cap_words
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨code, code_post⟩
  have hcode : code.val = codeOf c.val := by
    rw [code_post, UScalar.cast_val_eq, i1_post, UScalar.val_and, i_post,
      Nat.shiftRight_eq_div_pow, UScalar.ofNatCore_val_eq, and_65535, hw]
    exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; simp; scalar_tac)
  unfold codeOf at hcode
  split at hcode
  · rw [ite_eq_left (by scalar_tac)]
    simp only [WP.spec_ok]
    scalar_tac
  · obtain ⟨b, e, hb, he, hc, hclass⟩ := size_form h (by omega)
    have hx : c.val < 2 ^ System.Platform.numBits := c.hBounds
    have hlt : e < System.Platform.numBits :=
      (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (by rcases hb with rfl | rfl <;> omega)
    have hn := System.Platform.numBits_eq
    rw [ite_eq_right (by scalar_tac)]
    have h1 : (1#usize).val = 1 := rfl
    have h2 : (2#usize).val = 2 := rfl
    step*
    all_goals rw [UScalar.val_and, h1, and_1] at i2_post
    · exact small_usize (by omega)
    · show i6.val < System.Platform.numBits
      omega
    · have e3 : i3.val = b := by omega
      have e6 : i6.val = e := by omega
      rw [UScalar.eq_equiv, r_post, e3, e6, Nat.shiftLeft_eq, ← hc]
      exact Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; exact c.hBounds)

/-! ## The smallest size that fits -/

theorem size_double {p : Nat} (h : 5 ≤ p) : Spec.IsBlockSize (2 ^ p) :=
  .inr (.inl ⟨p - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩)

theorem size_halfway {p : Nat} (h : 5 ≤ p) : Spec.IsBlockSize (3 * 2 ^ (p - 2)) :=
  .inr (.inr ⟨p - 1, by omega, by rw [show p - 1 - 1 = p - 2 by omega]⟩)

theorem pow_split {p : Nat} (h : 2 ≤ p) : 2 ^ p = 4 * 2 ^ (p - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, Nat.mul_comm]; rfl

/-- No size lies between `2 ^ (p - 1)` and the two sizes above it. -/
theorem next_size {n p c : Nat} (hp : 5 ≤ p) (hlo : 2 ^ (p - 1) < n) (hc : Spec.IsBlockSize c)
    (hn : n ≤ c) : 3 * 2 ^ (p - 2) = c ∨ 2 ^ p ≤ c := by
  have h4 : 2 ^ 4 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases hc with h | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · omega
  · have : p - 1 < k + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (by omega)
    exact .inr (Nat.pow_le_pow_right (by omega) (by omega))
  · have e := pow_split (p := k + 1) (by omega)
    rw [show k + 1 - 2 = k - 1 by omega] at e
    have : p - 1 < k + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (by omega)
    by_cases q : p = k + 1
    · subst q; exact .inl (by rw [show k + 1 - 2 = k - 1 by omega])
    · have : 2 ^ p ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at e
      exact .inr (by omega)

/-- `block_size` gives the smallest size that has `n` words. The next power of
two has to fit a `usize`, which holds for each block that fits in memory. -/
theorem block_size_spec (n : Std.Usize) (h : n.val ≤ 2 ^ (System.Platform.numBits - 1)) :
    block_size n ⦃ c => n.val ≤ c.val ∧ Spec.IsBlockSize c.val ∧
      ∀ d, Spec.IsBlockSize d → n.val ≤ d → c.val ≤ d ⦄ := by
  have hn := System.Platform.numBits_eq
  unfold block_size
  split
  · have h16 : n.val ≤ 16 := by simp_all [global_simps]
    split
    · have h2 : n.val < 2 := by simp_all [global_simps]
      have e : HEADER_WORDS.val = 2 := by simp [global_simps]
      simp only [WP.spec_ok, e]
      exact ⟨by omega, .inl ⟨by omega, by omega⟩, fun d hd _ => two_le_size hd⟩
    · have h2 : ¬ n.val < 2 := by simp_all [global_simps]
      simp only [WP.spec_ok]
      exact ⟨le_refl _, .inl ⟨by omega, h16⟩, fun d _ hd => hd⟩
  · have h16 : ¬ n.val ≤ 16 := by simp_all [global_simps]
    step as ⟨i, i_post⟩
    have L := leading_zeros_val (x := i) (by omega)
    have l4 : 4 ≤ Nat.log 2 i.val := Nat.le_log_of_pow_le (by omega) (by omega)
    have lb : Nat.log 2 i.val < System.Platform.numBits - 1 :=
      Nat.log_lt_of_lt_pow (by omega) (by omega)
    have lo : 2 ^ Nat.log 2 i.val ≤ i.val := Nat.pow_log_le_self 2 (by omega)
    have hi : i.val < 2 ^ (Nat.log 2 i.val + 1) := Nat.lt_pow_succ_log_self (by omega) _
    generalize Nat.log 2 i.val = l at *
    step as ⟨i1, i1_post⟩
    subst i1_post
    step as ⟨i2, i2_post⟩
    have hu : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have e2 : i2.val = l + 1 := by omega
    have top : 2 ^ (l + 1) < 2 ^ System.Platform.numBits :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have up := pow_split (p := l + 1) (by omega)
    step as ⟨power, power_post⟩
    have ep : power.val = 2 ^ (l + 1) := by
      rw [power_post, e2, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; exact top)
    step as ⟨i3, i3_post⟩
    step as ⟨halfway, halfway_post⟩
    have eh : halfway.val = 3 * 2 ^ (l + 1 - 2) := by omega
    have next : ∀ d, Spec.IsBlockSize d → n.val ≤ d →
        3 * 2 ^ (l + 1 - 2) = d ∨ 2 ^ (l + 1) ≤ d := fun d =>
      next_size (by omega) (by rw [Nat.add_sub_cancel]; omega)
    split
    · have hle : n.val ≤ halfway.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hle, eh ▸ size_halfway (by omega), fun d hd hnd => ?_⟩
      have := next d hd hnd
      omega
    · have hle : ¬ n.val ≤ halfway.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by omega, ep ▸ size_double (by omega), fun d hd hnd => ?_⟩
      have := next d hd hnd
      omega

end flick_scalar.header
