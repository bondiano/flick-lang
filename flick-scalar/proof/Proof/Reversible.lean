import Spec

/-! Why the value encoding is reversible. -/

namespace Spec

theorem reversible : Reversible := by
  refine ⟨fun t p => ?_, fun i id p => ?_, fun v hv => ?_, fun w hw h => ?_⟩
  · unfold isTagged tagOf payloadOf tagged tagMask two46 two64
    refine ⟨by omega, decide_eq_true (by omega), by omega, by omega⟩
  · unfold tagOf nominalInnerOf nominalIdOf payload32Of nominal tagged tagMask two46 two42 two32
    refine ⟨by omega, by omega, by omega, by omega⟩
  · unfold payload32Of tagged tagMask two46 two32 intBits Flick.FixedWidth.wrap
    unfold IsI32 at hv
    simp only [ite_true]
    split <;> omega
  · unfold isTagged tagMask two64 at *
    simp only [decide_eq_false_iff_not] at h
    omega

end Spec
