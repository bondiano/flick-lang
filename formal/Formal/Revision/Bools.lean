import Formal.Contract.Compute
import Formal.Revision.Context

/-!
# Bodies compared at every `Bool`

A function of `Bool`s has finitely many arguments. `agree` evaluates both bodies at all of them,
which decides **body** without a certificate and without the checker: an independent answer to
hold against it.
-/

namespace Flick.Contract

mutual
/-- The same value, without a function in it. -/
def Val.same : Val → Val → Bool
  | .int m, .int n => m == n
  | .bool b, .bool c => b == c
  | .unit, .unit => true
  | .con c vs, .con d ws => c == d && Val.sameAll vs ws
  | _, _ => false
def Val.sameAll : List Val → List Val → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.same w && Val.sameAll vs ws
  | _, _ => false
end

mutual
theorem Val.same_sound : (v w : Val) → v.same w = true → v = w ∧ v.plain
  | .int _, .int _, h | .bool _, .bool _, h => by simp [Val.same] at h; simp [h, Val.plain]
  | .unit, .unit, _ => ⟨rfl, rfl⟩
  | .con c vs, .con d ws, h => by
    simp only [Val.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hp⟩ := Val.sameAll_sound vs ws h.2
    exact ⟨h.1 ▸ rfl, by simpa only [Val.plain] using hp⟩
  | .clo .., w, h | .fn .., w, h => by simp [Val.same] at h
  | .int _, .bool _, h | .int _, .unit, h | .int _, .con .., h | .int _, .clo .., h
  | .int _, .fn .., h | .bool _, .int _, h | .bool _, .unit, h | .bool _, .con .., h
  | .bool _, .clo .., h | .bool _, .fn .., h | .unit, .int _, h | .unit, .bool _, h
  | .unit, .con .., h | .unit, .clo .., h | .unit, .fn .., h | .con .., .int _, h
  | .con .., .bool _, h | .con .., .unit, h | .con .., .clo .., h | .con .., .fn .., h => by
    simp [Val.same] at h
theorem Val.sameAll_sound : (vs ws : List Val) → Val.sameAll vs ws = true →
    vs = ws ∧ Val.plainAll vs
  | [], [], _ => ⟨rfl, rfl⟩
  | v :: vs, w :: ws, h => by
    simp only [Val.sameAll, Bool.and_eq_true] at h
    obtain ⟨rfl, hv⟩ := v.same_sound w h.1
    obtain ⟨rfl, hs⟩ := Val.sameAll_sound vs ws h.2
    exact ⟨rfl, by simp [Val.plainAll, hv, hs]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.sameAll] at h
end

/-- All lists of `n` `Bool`s. -/
def bools : Nat → List (List Val)
  | 0 => [[]]
  | n + 1 => (bools n).flatMap fun vs => [.bool true :: vs, .bool false :: vs]

theorem mem_bools {P : Program} : (n : Nat) → {vals : List Val} →
    HasTys P vals (List.replicate n .bool) → vals ∈ bools n
  | 0, [], _ => by simp [bools]
  | n + 1, v :: vs, h => by
    simp only [List.replicate_succ, HasTys] at h
    simp only [bools, List.mem_flatMap]
    refine ⟨vs, mem_bools n h.2, ?_⟩
    cases v with
    | bool b => cases b <;> simp
    | _ => exact absurd h.1 (by simp [HasTy])
  | 0, _ :: _, h | _ + 1, [], h => by simp [List.replicate_succ, HasTys] at h

/-- Both bodies have a value at the arguments, and it is the same. -/
def agree (fuel : Nat) (P Q : Program) (g g' : Fn) (vals : List Val) : Bool :=
  match compute P fuel (.term .wraps (g.env vals) g.body),
    compute Q fuel (.term .wraps (g'.env vals) g'.body) with
  | some v, some w => v.same w
  | _, _ => false

/-- **Bodies that agree at every `Bool` are the same function of `Bool`s.** -/
theorem agree_all {fuel n : Nat} {P Q : Program} {g g' : Fn}
    (hty : g.params.map (·.2) = List.replicate n .bool)
    (h : (bools n).all (agree fuel P Q g g') = true) {vals : List Val}
    (hv : HasTys P vals (g.params.map (·.2))) :
    ∃ v, v.plain ∧ Yields P g vals v ∧ Yields Q g' vals v := by
  have := List.all_eq_true.mp h vals (mem_bools n (hty ▸ hv))
  simp only [agree] at this
  split at this
  · next v w hv hw =>
    obtain ⟨rfl, hplain⟩ := Val.same_sound v w this
    exact ⟨v, hplain, compute_sound hv, compute_sound hw⟩
  · simp at this

/-- So the new one gives the callers of the old one the same, whatever its contract. -/
theorem Kept.of_agree {fuel n : Nat} {P Q : Program} {f : Name} {g g' : Fn} {a : Arith}
    (hg : P.fn? f = some g) (hg' : Q.fn? f = some g') (hlen : g'.params.length = g.params.length)
    (hty : g.params.map (·.2) = List.replicate n .bool)
    (h : (bools n).all (agree fuel P Q g g') = true) : Kept a P Q f :=
  ⟨g, g', hg, hg', hlen, fun vals v _ hallows hv => by
    obtain ⟨w, hplain, hw, hw'⟩ := agree_all hty h hallows.1
    obtain rfl := hw.det hv
    exact ⟨hplain, hw'⟩⟩

end Flick.Contract
