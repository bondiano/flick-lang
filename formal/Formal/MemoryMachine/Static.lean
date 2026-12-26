import Formal.MemoryMachine.BufferPool

/-!
# Static Areas

`Static.area` reserves storage before the program runs. Its storage is a
budgeted block of exactly what a buffer pool of one slot costs: the pool's
slot record, then the slot's record and its elements. The root owner holds
the block until the program ends, so a claim is `poolAcquire`, a release is
`poolRelease`, and the close of a claiming owner returns the lease it still
holds (`reclaimHolder`), as for any pool (`BufferPool.lean`).

The block depends on the layout and the fill alone, never on the state that
makes it, so every instance of the program, and every reset, starts from the
same contents (`staticBlock_some`). The request fits its block exactly, its
slot starts at offset 0 whatever its alignment, and every element is the
fill. One lease holds the area at a time: while one does, a claim answers
that the area is taken, and once it is released the next claim succeeds
(`static_claim_once`). Claims and releases allocate nothing: they keep the
block's `store` (`poolAcquire_some`, `poolRelease_some`).
-/

namespace Flick.MemoryMachine

namespace ArenaBlock

variable {α : Type}

/-- The bytes a static area of `count` elements of `width` bytes reserves:
the pool's slot record, the slot's record and the elements. -/
def staticBudget (width count : Nat) : Nat := 2 * slotBytes + count * width

/-- The block of a static area of `count` elements of `code`, each `fill`,
and the index of its slot, or `none` for an invalid layout. -/
def staticBlock (align code count : Nat) (fill : α) : Option (ArenaBlock α × Nat) :=
  match elementWidth code with
  | none => none
  | some width => (fresh (staticBudget width count)).reservePool align code count 1 fill

/-- The block a granted static area holds: one slot, the pool's first, at
offset 0, filled, with no holder. -/
def staticFilled (width count : Nat) (fill : α) : ArenaBlock α :=
  { budget := staticBudget width count, offset := count * width, requests := 2
    buffers := [{ start := 0, elements := List.replicate count fill, role := .first }] }

theorem padding_zero (align : Nat) : padding 0 align = 0 := by
  simp [padding]

/-- A static area of a valid layout is always granted, in any state: its
block is the filled one, whatever was there before. -/
theorem staticBlock_some {align code count width : Nat} (fill : α)
    (hw : elementWidth code = some width) (ha : validAlign align width = true) :
    staticBlock align code count fill = some (staticFilled width count fill, 0) := by
  have hfit : (poolCost (fresh (α := α) (staticBudget width count)).offset align
      (count * width) 1).2 ≤ (fresh (α := α) (staticBudget width count)).remaining := by
    simp [poolCost, padding_zero, fresh, remaining, used, staticBudget, slotBytes]
    omega
  simp only [staticBlock, hw, reservePool, ha, hfit, and_self, Nat.zero_lt_one,
    ↓reduceIte]
  simp [addSlots, fresh, padding_zero, staticFilled]

/-- The request fits its block exactly: nothing of the budget is left, and
nothing is over it. -/
theorem staticFilled_exact (width count : Nat) (fill : α) :
    (staticFilled width count fill).remaining = 0 ∧ (staticFilled width count fill).Fits := by
  simp only [staticFilled, remaining, used, Fits, staticBudget, slotBytes]
  omega

/-- Every element of the area is the fill when the area is made. -/
theorem staticFilled_read (width count : Nat) (fill : α) {k : Nat} (hk : k < count) :
    (staticFilled width count fill).read 0 k = some fill := by
  simp [staticFilled, read, hk]

theorem staticFilled_slots (width count : Nat) (fill : α) :
    (staticFilled width count fill).poolSlots 0 = some [0] := by
  simp [staticFilled, poolSlots, roles, nextSlots]

/-- One lease at a time: the first claim takes the area, a second claim
while it is held answers that it is taken and changes nothing, and after the
release the next claim takes it again. -/
theorem static_claim_once (width count : Nat) (fill : α) (holder other : Nat) :
    ∃ held, (staticFilled width count fill).poolAcquire 0 holder = some (some (held, 0)) ∧
      held.poolAcquire 0 other = some none ∧
      ∃ freed, held.poolRelease 0 = some freed ∧
        ∃ again, freed.poolAcquire 0 other = some (some (again, 0)) := by
  refine ⟨(staticFilled width count fill).setHolder 0 (some holder), ?_, ?_, ?_⟩
  · simp [poolAcquire, poolSlots, roles, nextSlots, isFree, setHolder, staticFilled]
  · simp [poolAcquire, poolSlots, roles, nextSlots, isFree, setHolder, staticFilled]
  · let freed := ((staticFilled width count fill).setHolder 0 (some holder)).setHolder 0 none
    refine ⟨freed, ?_, freed.setHolder 0 (some other), ?_⟩
    · simp [freed, poolRelease, setHolder, staticFilled]
    · simp [freed, poolAcquire, poolSlots, roles, nextSlots, isFree, setHolder, staticFilled]

end ArenaBlock

end Flick.MemoryMachine
