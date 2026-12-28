import Proof.Bits
import Proof.Reversible

/-! The value word: every function of `value.rs` against `Spec`. -/

open Aeneas Aeneas.Std Result Bits

namespace flick_scalar.value

/-- Closes a goal between the arithmetic of a word and its definition in `Spec`. -/
macro "arith" : tactic => `(tactic| (
  simp only [Spec.tagged, Spec.nominal, Spec.tagOf, Spec.payloadOf, Spec.payload32Of,
    Spec.subtagOf, Spec.nominalInnerOf, Spec.nominalIdOf, Spec.intBits, Spec.tagMask,
    Spec.two32, Spec.two42, Spec.two46]
  <;> scalar_tac))

/-! ## Reading a word -/

theorem and_mask (w : Std.U64) :
    decide ((w &&& TAG_MASK) = TAG_MASK) = Spec.isTagged w.val := by
  have h := and_tagMask (w := w.val) (by scalar_tac)
  have e : (w &&& TAG_MASK) = TAG_MASK ↔ 18445618173802708992 ≤ w.val := by
    rw [UScalar.eq_equiv, UScalar.val_and, show TAG_MASK.val = 18445618173802708992 by
      simp [global_simps], h]
    scalar_tac
  exact decide_eq_decide.mpr e

@[step]
theorem is_tagged_bits_spec (w : Std.U64) :
    is_tagged_bits w ⦃ r => r = Spec.isTagged w.val ⦄ := by
  simpa [is_tagged_bits, lift, bne, BEq.beq] using and_mask w

@[step]
theorem is_f64_bits_spec (w : Std.U64) :
    is_f64_bits w ⦃ r => r = !Spec.isTagged w.val ⦄ := by
  have h : (w &&& TAG_MASK != TAG_MASK) = !decide ((w &&& TAG_MASK) = TAG_MASK) := by
    by_cases e : (w &&& TAG_MASK) = TAG_MASK <;> simp [e]
  simp [is_f64_bits, lift, h, and_mask]

@[step]
theorem tag_of_bits_spec (w : Std.U64) :
    tag_of_bits w ⦃ r => r.val = Spec.tagOf w.val ⦄ := by
  unfold tag_of_bits
  word
  arith

@[step]
theorem payload_of_bits_spec (w : Std.U64) :
    payload_of_bits w ⦃ r => r.val = Spec.payloadOf w.val ⦄ := by
  unfold payload_of_bits
  word
  arith

@[step]
theorem payload32_of_bits_spec (w : Std.U64) :
    payload32_of_bits w ⦃ r => r.val = Spec.payload32Of w.val ⦄ := by
  unfold payload32_of_bits
  word
  arith

@[step]
theorem subtag_of_bits_spec (w : Std.U64) :
    subtag_of_bits w ⦃ r => r.val = Spec.subtagOf w.val ⦄ := by
  unfold subtag_of_bits
  word
  arith

@[step]
theorem is_tagged_spec (w : Std.U64) :
    is_tagged w ⦃ r => r = Spec.isTagged w.val ⦄ := by
  simpa [is_tagged, lift, bne, BEq.beq] using and_mask w

@[step]
theorem val_tag_spec (w : Std.U64) :
    val_tag w ⦃ r => r.val = Spec.tagOf w.val ⦄ := by
  unfold val_tag
  word
  arith

@[step]
theorem val_payload32_spec (w : Std.U64) :
    val_payload32 w ⦃ r => r.val = Spec.payload32Of w.val ⦄ := by
  unfold val_payload32
  word
  arith

@[step]
theorem nominal_inner_tag_spec (w : Std.U64) :
    nominal_inner_tag w ⦃ r => r.val = Spec.nominalInnerOf w.val ⦄ := by
  unfold nominal_inner_tag
  word
  arith

@[step]
theorem nominal_tag_id_spec (w : Std.U64) :
    nominal_tag_id w ⦃ r => r.val = Spec.nominalIdOf w.val ⦄ := by
  unfold nominal_tag_id
  word
  arith

/-! ## Building a word -/

@[step]
theorem make_tagged_bits_spec (tag payload : Std.U64) :
    make_tagged_bits tag payload
      ⦃ r => r.val = Spec.tagged tag.val payload.val ⦄ := by
  unfold make_tagged_bits
  word
  rw [or_add₃ 50 46 fits fits fits fits]
  arith

@[step]
theorem val_unit_spec :
    val_unit
      ⦃ r => r.val = Spec.tagged 0 0 ⦄ := by
  unfold val_unit
  word
  arith

@[step]
theorem val_initializing_spec :
    val_initializing
      ⦃ r => r.val = Spec.tagged 14 0 ⦄ := by
  unfold val_initializing
  word
  arith

@[step]
theorem val_uninit_spec :
    val_uninit
      ⦃ r => r.val = Spec.tagged 15 0 ⦄ := by
  unfold val_uninit
  word
  arith

@[step]
theorem val_reuse_null_spec :
    val_reuse_null
      ⦃ r => r.val = Spec.tagged 6 0 ⦄ := by
  unfold val_reuse_null
  word
  arith

@[step]
theorem val_bool_spec (b : Bool) :
    val_bool b
      ⦃ r => r.val = Spec.tagged 1 (if b then 1 else 0) ⦄ := by
  unfold val_bool
  cases b <;> word <;> arith

@[step]
theorem val_int_spec (v : Std.I32) :
    val_int v
      ⦃ r => r.val = Spec.tagged 2 (Spec.intBits v.val) ⦄ := by
  unfold val_int
  word
  rw [or_add 46 fits fits]
  arith

@[step]
theorem val_ptr_spec (offset : Std.U32) :
    val_ptr offset
      ⦃ r => r.val = Spec.tagged 3 offset.val ⦄ := by
  unfold val_ptr
  word
  rw [or_add 46 fits fits]
  arith

@[step]
theorem val_external_cell_spec (idx : Std.U32) :
    val_external_cell idx
      ⦃ r => r.val = Spec.tagged 5 idx.val ⦄ := by
  unfold val_external_cell
  word
  rw [or_add 46 fits fits]
  arith

@[step]
theorem val_static_closure_spec (code table_idx : Std.U32) :
    val_static_closure code table_idx
      ⦃ r => r.val = Spec.tagged 4 (table_idx.val % 16384 * Spec.two32 + code.val) ⦄ := by
  unfold val_static_closure
  word
  rw [or_add₃ 46 32 fits fits fits fits]
  arith

/-- A subtag has 14 bits: the ones above them would change the tag. -/
@[step]
theorem val_small_num_spec (subtag bits32 : Std.U32) (h : subtag.val < 16384) :
    val_small_num subtag bits32
      ⦃ r => r.val = Spec.tagged 7 (subtag.val * Spec.two32 + bits32.val) ⦄ := by
  unfold val_small_num
  word
  rw [or_add₃ 46 32 fits fits fits fits]
  arith

@[step]
theorem val_nominal_spec (inner_tag : Std.U64) (tag_id payload32 : Std.U32) :
    val_nominal inner_tag tag_id payload32
      ⦃ r => r.val = Spec.nominal inner_tag.val tag_id.val payload32.val ⦄ := by
  unfold val_nominal
  word
  rw [or_add₄ 46 42 32 fits fits fits fits fits fits]
  arith

end flick_scalar.value
