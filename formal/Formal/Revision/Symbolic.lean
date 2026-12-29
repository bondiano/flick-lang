import Formal.Contract.World

/-!
# The same symbolic result

The checker runs a body on unknown arguments, and its result is a symbolic value. `Den.unique`: a
symbolic value without a function in it stands for one value in each world. So two bodies with
the same symbolic result return the same value. A value of a type parameter is a symbol that
nothing refines, and there the same result is the same argument.
-/

namespace Flick.Contract

mutual
/-- A symbolic value without a function in it has one value. -/
theorem Den.unique {P : Program} {W : World} {k : Kind} : (s : Sym) → {v w : Val} →
    s.escapes = false → Den P W k s v → Den P W k s w → v = w
  | .int _, v, w, _, h, h' | .bool _, v, w, _, h, h' | .unit, v, w, _, h, h' => by
    cases v <;> cases w <;> simp_all [Den]
  | .expr _, v, w, _, h, h' => by
    cases v <;> cases w <;> simp only [Den] at h h'
    rw [← h.1, ← h'.1]
  | .sym _ _, v, w, _, h, h' => by
    simp only [Den] at h h'
    exact h.2.1.symm.trans h'.2.1
  | .con c ss, v, w, hs, h, h' => by
    cases v <;> cases w <;> simp only [Den] at h h'
    simp only [Sym.escapes] at hs
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    rw [Dens.unique ss hs h h']
  | .clo .., _, _, hs, _, _ | .fn .., _, _, hs, _, _ => by simp [Sym.escapes] at hs
theorem Dens.unique {P : Program} {W : World} {k : Kind} : (ss : List Sym) → {vs ws : List Val} →
    Sym.escapesAny ss = false → Dens P W k ss vs → Dens P W k ss ws → vs = ws
  | [], vs, ws, _, h, h' => by cases vs <;> cases ws <;> simp_all [Dens]
  | s :: ss, vs, ws, hs, h, h' => by
    cases vs <;> cases ws <;> simp only [Dens] at h h'
    simp only [Sym.escapesAny, Bool.or_eq_false_iff] at hs
    rw [Den.unique s hs.1 h.1 h'.1, Dens.unique ss hs.2 h.2 h'.2]
end

end Flick.Contract
