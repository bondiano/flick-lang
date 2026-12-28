import Proof.Numeric
import Proof.Value
import Proof.BlockSize

/-!
# What is proved of `flick-scalar`

`FlickScalar.lean` is the Rust of the crate as Aeneas translates it. For each
function there is a theorem `NAME_spec`: for every argument its Rust type admits
(and the condition the theorem names, if any) the function returns, without a
panic, an overflow or divergence, the value the specification gives. The theorems
below put these together: a value or a header gives back what it was made from.
-/

open Aeneas Aeneas.Std Result

namespace flick_scalar

namespace value

/-- An `Int` comes back from its word, under the numeric policy. -/
theorem int_round_trip (v : Std.I32) :
    val_int v ⦃ w => is_tagged w ⦃ r => r = true ⦄ ∧ val_tag w ⦃ r => r = TAG_INT ⦄ ∧
      val_payload32 w ⦃ r => Flick.FixedWidth.wrap 32 true r.val = v.val ⦄ ⦄ := by
  refine WP.spec_mono (val_int_spec v) fun w hw => ⟨?_, ?_, ?_⟩
  · refine WP.spec_mono (is_tagged_spec w) fun r hr => ?_
    rw [hr, hw]; exact (Spec.reversible.1 _ _).2.1
  · refine WP.spec_mono (val_tag_spec w) fun r hr => ?_
    rw [hw, (Spec.reversible.1 _ _).2.2.1] at hr
    rw [UScalar.eq_equiv, hr]; simp [global_simps]
  · refine WP.spec_mono (val_payload32_spec w) fun r hr => ?_
    rw [hr, hw]; exact Spec.reversible.2.2.1 _ (numeric.isI32 v)

/-- A nominal value gives back the tag of its payload, its tag id and its payload. -/
theorem nominal_round_trip (inner : Std.U64) (id payload : Std.U32) (hi : inner.val < 16)
    (hid : id.val < 1024) :
    val_nominal inner id payload ⦃ w => nominal_inner_tag w ⦃ r => r = inner ⦄ ∧
      nominal_tag_id w ⦃ r => r = id ⦄ ∧ val_payload32 w ⦃ r => r = payload ⦄ ⦄ := by
  have h := Spec.reversible.2.1 inner.val id.val payload.val
  refine WP.spec_mono (val_nominal_spec inner id payload) fun w hw => ⟨?_, ?_, ?_⟩
  · refine WP.spec_mono (nominal_inner_tag_spec w) fun r hr => ?_
    rw [UScalar.eq_equiv, hr, hw, h.2.1]; omega
  · refine WP.spec_mono (nominal_tag_id_spec w) fun r hr => ?_
    rw [UScalar.eq_equiv, hr, hw, h.2.2.1]; omega
  · refine WP.spec_mono (val_payload32_spec w) fun r hr => ?_
    rw [UScalar.eq_equiv, hr, hw, h.2.2.2, Spec.two32]; scalar_tac

end value

namespace header

/-- The first word of a header gives its four parts back. -/
theorem word0_round_trip (kind flags : Std.U8) (slots : Std.U16) (rc : Std.U32) :
    pack_word0 kind flags slots rc ⦃ w => word0_kind w ⦃ r => r = kind ⦄ ∧
      word0_flags w ⦃ r => r = flags ⦄ ∧ word0_slot_count w ⦃ r => r = slots ⦄ ∧
      word0_refcount w ⦃ r => r = rc ⦄ ⦄ := by
  refine WP.spec_mono (pack_word0_spec kind flags slots rc) fun w hw => ?_
  simp only [Spec.word0, Spec.two32] at hw
  refine ⟨WP.spec_mono (word0_kind_spec w) ?_, WP.spec_mono (word0_flags_spec w) ?_,
    WP.spec_mono (word0_slot_count_spec w) ?_, WP.spec_mono (word0_refcount_spec w) ?_⟩ <;>
  · intro r hr
    rw [UScalar.eq_equiv]
    scalar_tac

/-- The second word of a header gives its three parts back, for each size of blocks. -/
theorem word1_round_trip (aux : Std.U32) (c : Std.Usize) (info : Std.U16)
    (h : Spec.IsBlockSize c.val) :
    pack_word1 aux c info ⦃ w => word1_aux_id w ⦃ r => r = aux ⦄ ∧
      word1_cap_words w ⦃ r => r = c ⦄ ∧ word1_meta w ⦃ r => r = info ⦄ ⦄ := by
  have h2 := two_le_size h
  have hc : codeOf c.val < 65536 := by
    have := class_lt h2
    unfold codeOf
    split <;> omega
  refine WP.spec_mono (pack_word1_spec aux c info h2) fun w hw => ?_
  simp only [Spec.word1, Spec.two32] at hw
  refine ⟨WP.spec_mono (word1_aux_id_spec w) ?_, word1_cap_words_spec w c h (by scalar_tac),
    WP.spec_mono (word1_meta_spec w) ?_⟩ <;>
  · intro r hr
    rw [UScalar.eq_equiv]
    scalar_tac

end header

end flick_scalar
