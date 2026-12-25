/-!
# Budgeted Arena Blocks

A budgeted arena, made by `Arena.make_in`, pays for each request with the
padding that aligns it, its payload and a slot record of `slotBytes`. A
request succeeds exactly when that cost fits what the budget has left, so an
exact fit succeeds and one byte short fails. A refused request returns
`none` and the caller keeps the block it had. Every request keeps the used
bytes within the budget, and a buffer starts at a multiple of its
alignment. A write needs an index within the buffer, and it changes neither
the budget, nor the offset, nor the request count.

Elements are abstract here (`α`): the machine keeps one value per element,
while the VM keeps their little-endian bytes. The owner's close retires the
arena and releases its block together with its other arenas
(`retireOwnerArenas`). A buffer may be a slot of a buffer pool, with the
owner it is leased to (`BufferPool.lean`).
-/

namespace Flick.MemoryMachine

/-- The operations of `flick_ir::memory::ArenaIntrinsic`. -/
inductive ArenaOp where
  | support
  | makeIn
  | remaining
  | offset
  | place
  | bufferIn
  | capacity
  | read
  | write
  | elements
  | alignment
  | poolMake
  | poolFree
  | poolAcquire
  | poolRelease
  | staticArea
  | poolAcquireZeroed
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The bytes each request charges for its slot record. -/
def slotBytes : Nat := 16

/-- The width of each element code: u8 u16 u32 i32 i64 f32 f64. -/
def elementWidth : Nat → Option Nat
  | 0 => some 1
  | 1 => some 2
  | 2 => some 4
  | 3 => some 4
  | 4 => some 8
  | 5 => some 4
  | 6 => some 8
  | _ => none

/-- An alignment is a power of two at least the element's width. -/
def validAlign (align width : Nat) : Bool :=
  width ≤ align && align &&& (align - 1) == 0

/-- The bytes that move `offset` up to a multiple of `align`. -/
def padding (offset align : Nat) : Nat := (align - offset % align) % align

/-- The largest power of two, at most 8, that `start` is a multiple of: the
block's start is 8-byte aligned. -/
def startAlignment (start : Nat) : Nat :=
  if start % 8 = 0 then 8 else if start % 4 = 0 then 4 else if start % 2 = 0 then 2 else 1

/-- What a buffer is to the pools of its block: no slot, the first slot of a
pool, or a later slot of the pool before it. -/
inductive SlotRole where
  | plain
  | first
  | next
  deriving DecidableEq, Repr, BEq, Inhabited

structure ArenaBuffer (α : Type) where
  start : Nat
  elements : List α
  role : SlotRole := .plain
  /-- The owner a pool slot is leased to. -/
  holder : Option Nat := none
  /-- A zeroed lease clears its payload once more on return. -/
  zeroOnReturn : Bool := false
  /-- The generation of the host operation that works with the slot now
  (`HostLease.lean`). -/
  flight : Option Nat := none
  deriving Repr, BEq, Inhabited

structure ArenaBlock (α : Type) where
  budget : Nat
  offset : Nat
  requests : Nat
  buffers : List (ArenaBuffer α)
  /-- The generation of the last host operation. None is used again. -/
  generation : Nat := 0
  deriving Repr, BEq, Inhabited

namespace ArenaBlock

variable {α : Type}

def fresh (budget : Nat) : ArenaBlock α := { budget, offset := 0, requests := 0, buffers := [] }

/-- Payload, padding and slot records given out so far. -/
def used (b : ArenaBlock α) : Nat := b.offset + slotBytes * b.requests

def remaining (b : ArenaBlock α) : Nat := b.budget - b.used

/-- What a request of `payload` bytes at a multiple of `align` costs. -/
def cost (b : ArenaBlock α) (align payload : Nat) : Nat :=
  padding b.offset align + payload + slotBytes

/-- The used bytes stay within the budget. -/
def Fits (b : ArenaBlock α) : Prop := b.used ≤ b.budget

/-- A slot record alone, as `place` charges. -/
def reserveSlot (b : ArenaBlock α) : Option (ArenaBlock α) :=
  if b.cost 1 0 ≤ b.remaining then some { b with requests := b.requests + 1 } else none

/-- A buffer of `count` elements of `code`, each one `fill`, and its index. -/
def reserveBuffer (b : ArenaBlock α) (align code count : Nat) (fill : α) :
    Option (ArenaBlock α × Nat) :=
  match elementWidth code with
  | none => none
  | some width =>
      if validAlign align width ∧ b.cost align (count * width) ≤ b.remaining then
        let start := b.offset + padding b.offset align
        some ({ b with
                offset := start + count * width
                requests := b.requests + 1
                buffers := b.buffers ++ [{ start, elements := List.replicate count fill }] },
              b.buffers.length)
      else none

def read (b : ArenaBlock α) (i k : Nat) : Option α := do
  let buf ← b.buffers[i]?
  buf.elements[k]?

/-- Replaces element `k` of buffer `i` and returns the old one. -/
def write (b : ArenaBlock α) (i k : Nat) (x : α) : Option (ArenaBlock α × α) :=
  match b.buffers[i]? with
  | none => none
  | some buf =>
      match buf.elements[k]? with
      | none => none
      | some old =>
          some ({ b with buffers := b.buffers.set i { buf with elements := buf.elements.set k x } },
            old)

theorem fresh_fits (budget : Nat) : (fresh budget : ArenaBlock α).Fits := by
  simp [Fits, fresh, used]

theorem padding_aligns (offset align : Nat) (h : 0 < align) :
    (offset + padding offset align) % align = 0 := by
  unfold padding
  have hr := Nat.mod_lt offset h
  have hd := Nat.div_add_mod offset align
  by_cases h0 : offset % align = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, h0]
  · have hlt : align - offset % align < align := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have he : offset + (align - offset % align) = align * (offset / align + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [he, Nat.mul_mod_right]

theorem padding_one (offset : Nat) : padding offset 1 = 0 := by
  unfold padding
  exact Nat.mod_one _

theorem slot_cost (b : ArenaBlock α) : b.cost 1 0 = slotBytes := by
  simp [cost, padding_one]

theorem reserveSlot_isSome (b : ArenaBlock α) :
    b.reserveSlot.isSome ↔ slotBytes ≤ b.remaining := by
  unfold reserveSlot
  rw [slot_cost]
  split <;> simp_all

theorem reserveSlot_used {b b' : ArenaBlock α} (h : b.reserveSlot = some b') :
    b'.budget = b.budget ∧ b'.used = b.used + slotBytes ∧ b'.Fits := by
  unfold reserveSlot at h
  rw [slot_cost] at h
  split at h
  · rename_i hle
    cases h
    simp only [used, remaining, slotBytes] at hle
    refine ⟨rfl, ?_, ?_⟩
    · simp only [used, slotBytes]
      omega
    · simp only [Fits, used, slotBytes]
      omega
  · cases h

theorem reserveBuffer_isSome (b : ArenaBlock α) {align code count width : Nat} (fill : α)
    (hw : elementWidth code = some width) :
    (b.reserveBuffer align code count fill).isSome ↔
      validAlign align width = true ∧ b.cost align (count * width) ≤ b.remaining := by
  unfold reserveBuffer
  rw [hw]
  split <;> simp_all

/-- A request whose cost uses up the budget exactly succeeds. -/
theorem exact_fit_succeeds (b : ArenaBlock α) {align code count width : Nat} (fill : α)
    (hw : elementWidth code = some width) (ha : validAlign align width = true)
    (h : b.used + b.cost align (count * width) = b.budget) :
    (b.reserveBuffer align code count fill).isSome := by
  rw [reserveBuffer_isSome b fill hw]
  refine ⟨ha, ?_⟩
  unfold remaining
  omega

/-- A request one byte over the budget is refused. -/
theorem one_byte_short_fails (b : ArenaBlock α) {align code count width : Nat} (fill : α)
    (hw : elementWidth code = some width)
    (h : b.used + b.cost align (count * width) = b.budget + 1) :
    b.reserveBuffer align code count fill = none := by
  have hc : slotBytes ≤ b.cost align (count * width) := by
    simp only [cost]
    omega
  have hn : ¬ (b.reserveBuffer align code count fill).isSome := by
    rw [reserveBuffer_isSome b fill hw]
    intro ⟨_, hle⟩
    simp only [remaining, slotBytes] at hle hc
    omega
  simpa using hn

/-- A granted buffer costs exactly `cost`, stays within the budget, starts at
a multiple of its alignment and holds `count` copies of `fill`. -/
theorem reserveBuffer_some {b b' : ArenaBlock α} {align code count width i : Nat} {fill : α}
    (hw : elementWidth code = some width)
    (h : b.reserveBuffer align code count fill = some (b', i)) :
    b'.budget = b.budget ∧ b'.used = b.used + b.cost align (count * width) ∧ b'.Fits ∧
      ∃ buf, b'.buffers[i]? = some buf ∧ buf.elements = List.replicate count fill ∧
        (0 < align → buf.start % align = 0) := by
  unfold reserveBuffer at h
  by_cases hv : validAlign align width = true ∧ b.cost align (count * width) ≤ b.remaining
  · simp only [hw, hv, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, ?_,
      { start := b.offset + padding b.offset align, elements := List.replicate count fill }, ?_,
      rfl, padding_aligns b.offset align⟩
    · simp only [used, cost, slotBytes]
      omega
    · have hle := hv.2
      simp only [Fits, used, cost, remaining, slotBytes] at hle ⊢
      omega
    · simp
  · simp [hw, hv] at h

theorem write_keeps_budget {b b' : ArenaBlock α} {i k : Nat} {x old : α}
    (h : b.write i k x = some (b', old)) :
    b'.budget = b.budget ∧ b'.offset = b.offset ∧ b'.requests = b.requests ∧
      b'.remaining = b.remaining ∧ b'.buffers.length = b.buffers.length := by
  unfold write at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp [remaining, used]

theorem write_fits {b b' : ArenaBlock α} {i k : Nat} {x old : α}
    (hf : b.Fits) (h : b.write i k x = some (b', old)) : b'.Fits := by
  obtain ⟨hb, ho, hr, -, -⟩ := write_keeps_budget h
  simp only [Fits, used] at hf ⊢
  rw [hb, ho, hr]
  exact hf

theorem write_read {b b' : ArenaBlock α} {i k : Nat} {x old : α}
    (h : b.write i k x = some (b', old)) : b'.read i k = some x := by
  unfold write at h
  split at h
  · cases h
  · rename_i buf hbuf
    split at h
    · cases h
    · rename_i old' hold
      cases h
      have hi : i < b.buffers.length := (List.getElem?_eq_some_iff.mp hbuf).1
      have hk : k < buf.elements.length := (List.getElem?_eq_some_iff.mp hold).1
      simp [read, hi, hk]

theorem write_out_of_range {b : ArenaBlock α} {i k : Nat} {x : α} {buf : ArenaBuffer α}
    (hbuf : b.buffers[i]? = some buf) (hk : buf.elements.length ≤ k) : b.write i k x = none := by
  simp [write, hbuf, List.getElem?_eq_none hk]

end ArenaBlock

end Flick.MemoryMachine
