import Proof.Bits
import Spec

/-! The header words: every function of `header.rs` that packs or reads a word,
and that a header gives back what it was packed from. -/

open Aeneas Aeneas.Std Result Bits

namespace flick_scalar.header

/-! ## Masks with a hole -/

theorem not_flags : (~~~ 65280#u64).val = 18446744073709486335 := by decide
theorem not_low32 : (~~~ 4294967295#u64).val = 18446744069414584320 := by decide

theorem and_not_low32 {w : Nat} (hw : w < 18446744073709551616) :
    w &&& 18446744069414584320 = w / 4294967296 * 4294967296 := by
  have h := and_high (x := w) (m := 4294967295) (k := 32)
  rw [and_low32] at h
  exact h.trans (by omega)

theorem and_not_flags {w : Nat} (hw : w < 18446744073709551616) :
    w &&& 18446744073709486335 = w / 65536 * 65536 + w % 256 := by
  have h := and_high (x := w) (m := 2 ^ 48 - 1) (k := 16)
  rw [and_low] at h
  have e : 18446744073709486335 = (2 ^ 48 - 1) * 2 ^ 16 ||| 255 := by decide
  rw [e, Nat.and_or_distrib_left, h, and_255, or_add 16 (by omega) (by omega)]
  omega

/-! ## The first word -/

@[step]
theorem pack_word0_spec (kind flags : Std.U8) (slots : Std.U16) (rc : Std.U32) :
    pack_word0 kind flags slots rc
      ⦃ w => w.val = Spec.word0 kind.val flags.val slots.val rc.val ⦄ := by
  unfold pack_word0
  word
  rw [or_up₄ 8 16 32 fits fits fits fits fits fits]
  simp only [Spec.word0, Spec.two32]
  scalar_tac

@[step]
theorem word0_kind_spec (w : Std.U64) : word0_kind w ⦃ r => r.val = w.val % 256 ⦄ := by
  unfold word0_kind
  word

@[step]
theorem word0_flags_spec (w : Std.U64) : word0_flags w ⦃ r => r.val = w.val / 256 % 256 ⦄ := by
  unfold word0_flags
  word

@[step]
theorem word0_slot_count_spec (w : Std.U64) :
    word0_slot_count w ⦃ r => r.val = w.val / 65536 % 65536 ⦄ := by
  unfold word0_slot_count
  word

@[step]
theorem word0_refcount_spec (w : Std.U64) :
    word0_refcount w ⦃ r => r.val = w.val / 4294967296 ⦄ := by
  unfold word0_refcount
  word

@[step]
theorem word0_with_refcount_spec (w : Std.U64) (rc : Std.U32) :
    word0_with_refcount w rc ⦃ r => r.val = w.val % 4294967296 + rc.val * 4294967296 ⦄ := by
  unfold word0_with_refcount
  word
  rw [or_up 32 fits fits]
  scalar_tac

@[step]
theorem word0_with_flags_spec (w : Std.U64) (flags : Std.U8) :
    word0_with_flags w flags
      ⦃ r => r.val = w.val / 65536 * 65536 + flags.val * 256 + w.val % 256 ⦄ := by
  unfold word0_with_flags
  step*
  rw [UScalar.val_or, i1_post, UScalar.val_and, i_post, not_flags, and_not_flags (by scalar_tac),
    i3_post, i2_post, U8.cast_U64_val_eq, Nat.shiftLeft_eq, u64_size,
    ← or_add 16 fits fits, Nat.or_right_comm, or_add₃ 16 8 fits fits fits fits]
  scalar_tac

/-! ## The second word -/

@[step]
theorem word1_aux_id_spec (w : Std.U64) :
    word1_aux_id w ⦃ r => r.val = w.val % 4294967296 ⦄ := by
  unfold word1_aux_id
  word

@[step]
theorem with_aux_spec (w : Std.U64) (aux : Std.U32) :
    with_aux w aux ⦃ r => r.val = w.val / 4294967296 * 4294967296 + aux.val ⦄ := by
  unfold with_aux
  step*
  rw [UScalar.val_or, i1_post, UScalar.val_and, i_post, not_low32, and_not_low32 (by scalar_tac),
    i2_post, U32.cast_U64_val_eq, or_add 32 fits fits]

@[step]
theorem word1_meta_spec (w : Std.U64) :
    word1_meta w ⦃ r => r.val = w.val / 281474976710656 ⦄ := by
  unfold word1_meta
  word
  scalar_tac

/-! ## Slots -/

theorem inline_slots_spec (slots : Std.Usize) :
    inline_slots slots ⦃ r => match r with
      | some n => n.val = slots.val ∧ slots.val ≤ 65533
      | none => 65533 < slots.val ⦄ := by
  have m : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by
    rw [U16.cast_Usize_val_eq]
    rfl
  unfold inline_slots
  step*
  all_goals simp_all only [global_simps, UScalar.cast_val_eq]
  all_goals scalar_tac

end flick_scalar.header
