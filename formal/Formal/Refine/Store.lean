import Formal.LocalControl

/-!
# Store Snapshots and Mutable Local Updates (refinements.md §10, #2760)

Separates immutable snapshots captured before a mutable update from the updated
store, and shows that an assignment whose RHS exits via `break_` or `continue_`
does not apply its write.
-/

namespace Flick.Refine

open Flick.LocalControl

/-- Functional store update at binding `x` with value `v`. -/
def updateStore {κ ν : Type} [DecidableEq κ] (s : κ → ν) (x : κ) (v : ν) : κ → ν :=
  fun y => if y = x then v else s y

/-- An immutable snapshot captured before writing `x` retains the pre-write value and any
predicate holding of it, while the store at `x` reflects `v` and every unrelated binding `y ≠ x`
retains its prior value. -/
theorem snapshot_stable_across_update {κ ν : Type} [DecidableEq κ]
    (s : κ → ν) (x y : κ) (v : ν) (P : ν → Prop)
    (hsnap : P (s x)) (hne : y ≠ x) :
    let snap := s x
    let s' := updateStore s x v
    P snap ∧ s' x = v ∧ s' y = s y := by
  refine ⟨hsnap, ?_, ?_⟩
  · simp [updateStore]
  · simp [updateStore, hne]

/-- Labeled assignment: writes `write s v` only when the RHS completes normally; exiting via
`break_`, `continue_` or `raised` does not apply the write. -/
def assignL {ι σ α β ε : Type} (rhs : LabeledCompletion ι σ α β ε) (write : σ → α → σ) :
    LabeledCompletion ι σ Unit β ε :=
  rhs.bind (fun s v => .normal () (write s v))

theorem assignL_break_no_write {ι σ α β ε : Type} (target : ι) (v : β) (s : σ)
    (write : σ → α → σ) :
    assignL (.break_ target v s : LabeledCompletion ι σ α β ε) write = .break_ target v s := rfl

theorem assignL_continue_no_write {ι σ α β ε : Type} (target : ι) (s : σ)
    (write : σ → α → σ) :
    assignL (.continue_ target s : LabeledCompletion ι σ α β ε) write = .continue_ target s := rfl

end Flick.Refine
