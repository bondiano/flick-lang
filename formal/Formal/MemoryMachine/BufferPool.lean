import Formal.MemoryMachine.ArenaBlock

/-!
# Buffer Pools

`BufferPool.make_in` reserves a pool in one request: a slot record for the
pool, then a buffer for each slot, each charged as `reserveBuffer` charges.
The pool fits whole, or the caller keeps the block it had. Its first buffer
is the pool's `first` slot and the others are `next` slots, as the VM marks
them, and each slot holds `count` copies of the fill.

A slot is leased to one owner at a time, its `holder`. `poolAcquire` leases
the first free slot, or answers that none is free. `poolRelease` returns a
leased slot, and the close of an owner returns every slot it still holds
(`reclaimHolder`). None of them changes the budget, the offset, the request
count, or a buffer's start, elements or role (`store`): leasing allocates
nothing. The machine separately clears a zeroed lease when it is issued
and before publishing its return, including on owner close. A slot that a
host operation still works with is not free, also when its lease went back
(`HostLease.lean`).
-/

namespace Flick.MemoryMachine

namespace ArenaBlock

variable {α : Type}

/-- The offset after `n` slots of `payload` bytes at multiples of `align`
from `offset`, and what they cost together with the pool's slot record. -/
def poolCost (offset align payload : Nat) : Nat → Nat × Nat
  | 0 => (offset, slotBytes)
  | n + 1 =>
      let prev := poolCost offset align payload n
      (prev.1 + padding prev.1 align + payload, prev.2 + padding prev.1 align + payload + slotBytes)

/-- Appends `n` slots of `count` elements of `width` bytes, each charged as
`reserveBuffer` charges, the first of them the pool's `first` slot. -/
def addSlots (b : ArenaBlock α) (align width count : Nat) (fill : α) : Nat → ArenaBlock α
  | 0 => b
  | n + 1 =>
      let b' := addSlots b align width count fill n
      let start := b'.offset + padding b'.offset align
      { b' with
        offset := start + count * width
        requests := b'.requests + 1
        buffers := b'.buffers ++
          [{ start, elements := List.replicate count fill,
             role := if n = 0 then .first else .next }] }

/-- A pool of `slots` slots of `count` elements of `code`, each `fill`, and
the index of its first slot. -/
def reservePool (b : ArenaBlock α) (align code count slots : Nat) (fill : α) :
    Option (ArenaBlock α × Nat) :=
  match elementWidth code with
  | none => none
  | some width =>
      if 0 < slots ∧ validAlign align width = true ∧
          (poolCost b.offset align (count * width) slots).2 ≤ b.remaining then
        some (addSlots { b with requests := b.requests + 1 } align width count fill slots,
          b.buffers.length)
      else none

def roles (b : ArenaBlock α) : List SlotRole := b.buffers.map (·.role)

/-- The `next` slots at the start of `rs`. -/
def nextSlots : List SlotRole → Nat
  | .next :: rest => nextSlots rest + 1
  | _ => 0

/-- The indices of the slots of the pool whose first slot is `first`, or
`none` when `first` is no pool's first slot. -/
def poolSlots (b : ArenaBlock α) (first : Nat) : Option (List Nat) :=
  match b.roles[first]? with
  | some .first => some (List.range' first (1 + nextSlots (b.roles.drop (first + 1))))
  | _ => none

/-- Whether buffer `i` is held by no lease and no host operation. -/
def isFree (b : ArenaBlock α) (i : Nat) : Bool :=
  match b.buffers[i]? with
  | some buf => buf.holder.isNone && buf.flight.isNone
  | none => false

def holderOf (b : ArenaBlock α) (i : Nat) : Option Nat := b.buffers[i]? >>= (·.holder)

/-- The generation of the host operation that works with buffer `i`. -/
def flightOf (b : ArenaBlock α) (i : Nat) : Option Nat := b.buffers[i]? >>= (·.flight)

/-- Whether a host operation works with any slot of the block. -/
def inFlight (b : ArenaBlock α) : Bool := b.buffers.any (·.flight.isSome)

/-- The number of free slots of the pool from `first`. -/
def poolFree (b : ArenaBlock α) (first : Nat) : Option Nat :=
  (b.poolSlots first).map fun slots => (slots.filter b.isFree).length

def setHolder (b : ArenaBlock α) (i : Nat) (holder : Option Nat) : ArenaBlock α :=
  match b.buffers[i]? with
  | some buf => { b with buffers := b.buffers.set i { buf with holder } }
  | none => b

/-- Leases the first free slot of the pool from `first` to `holder`:
`some none` when every slot is leased, `none` when `first` is no pool. -/
def poolAcquire (b : ArenaBlock α) (first holder : Nat) :
    Option (Option (ArenaBlock α × Nat)) :=
  (b.poolSlots first).map fun slots =>
    (slots.find? b.isFree).map fun i => (b.setHolder i (some holder), i)

/-- Returns leased slot `i` to its pool, or `none` when it is no leased slot. -/
def poolRelease (b : ArenaBlock α) (i : Nat) : Option (ArenaBlock α) :=
  match b.buffers[i]? with
  | some buf => if buf.role ≠ .plain ∧ buf.holder.isSome then some (b.setHolder i none) else none
  | none => none

/-- Returns every slot `holder` leases, as the close of `holder` does. -/
def reclaimHolder (b : ArenaBlock α) (holder : Nat) : ArenaBlock α :=
  { b with buffers := b.buffers.map fun buf =>
      if buf.holder = some holder then { buf with holder := none } else buf }

/-- Mark a new zeroed lease and clear its payload, leaving adjacent slots alone. -/
def startZeroed (b : ArenaBlock α) (i : Nat) (zero : α) : ArenaBlock α :=
  { b with buffers := b.buffers.modify i fun buf =>
      { buf with elements := List.replicate buf.elements.length zero, zeroOnReturn := true } }

/-- A lease's return policy expires with that lease, even for an empty slot. -/
def clearOnReturn (zero : α) (buf : ArenaBuffer α) : ArenaBuffer α :=
  if buf.zeroOnReturn then
    { buf with elements := List.replicate buf.elements.length zero, zeroOnReturn := false }
  else buf

def finishLease (b : ArenaBlock α) (i : Nat) (zero : α) : ArenaBlock α :=
  { b with buffers := b.buffers.modify i (clearOnReturn zero) }

/-- Only slots still held by the closing owner are eligible for clearing. -/
def clearHeld (b : ArenaBlock α) (holder : Nat) (zero : α) : ArenaBlock α :=
  { b with buffers := b.buffers.map fun buf =>
      if buf.holder = some holder then clearOnReturn zero buf else buf }

theorem clearHeld_holderOf (b : ArenaBlock α) (holder i : Nat) (zero : α) :
    (b.clearHeld holder zero).holderOf i = b.holderOf i := by
  simp only [holderOf, clearHeld, List.getElem?_map]
  cases b.buffers[i]? with
  | none => rfl
  | some buf =>
    by_cases h : buf.holder = some holder <;>
      cases hz : buf.zeroOnReturn <;> simp [h, clearOnReturn, hz]

/-- On cancellation a marked slot is free and zeroed, regardless of its last write. -/
theorem reclaim_zeroed {b : ArenaBlock α} {i holder : Nat} {buf : ArenaBuffer α}
    (zero : α) (hi : b.buffers[i]? = some buf) (hh : buf.holder = some holder)
    (hz : buf.zeroOnReturn = true) :
    ((b.clearHeld holder zero).reclaimHolder holder).buffers[i]? =
      some { buf with elements := List.replicate buf.elements.length zero,
                      holder := none, zeroOnReturn := false } := by
  simp [clearHeld, reclaimHolder, List.getElem?_map, hi, hh, clearOnReturn, hz]

/-- The block without its leases: what leasing leaves as it was. -/
def store (b : ArenaBlock α) : Nat × Nat × Nat × List (Nat × List α × SlotRole) :=
  (b.budget, b.offset, b.requests, b.buffers.map fun buf => (buf.start, buf.elements, buf.role))

theorem store_remaining {b b' : ArenaBlock α} (h : b'.store = b.store) :
    b'.budget = b.budget ∧ b'.remaining = b.remaining ∧ (b'.Fits ↔ b.Fits) := by
  simp only [store, Prod.mk.injEq] at h
  obtain ⟨hb, ho, hr, -⟩ := h
  simp [remaining, Fits, used, hb, ho, hr]

theorem store_roles {b b' : ArenaBlock α} (h : b'.store = b.store) : b'.roles = b.roles := by
  simp only [store, Prod.mk.injEq] at h
  have := congrArg (List.map fun x : Nat × List α × SlotRole => x.2.2) h.2.2.2
  simpa [roles, List.map_map, Function.comp_def] using this

theorem setHolder_store (b : ArenaBlock α) (i : Nat) (holder : Option Nat) :
    (b.setHolder i holder).store = b.store := by
  unfold setHolder
  split
  · rename_i buf hbuf
    have hi := (List.getElem?_eq_some_iff.mp hbuf)
    simp only [store, List.map_set, Prod.mk.injEq, true_and]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    by_cases hj : i = j
    · subst hj
      simp [hi.1, ← hi.2]
    · simp [hj]
  · rfl

theorem setHolder_holderOf (b : ArenaBlock α) (i : Nat) (holder : Option Nat)
    (hi : i < b.buffers.length) : (b.setHolder i holder).holderOf i = holder := by
  simp [setHolder, holderOf, hi]

theorem setHolder_other (b : ArenaBlock α) {i j : Nat} (holder : Option Nat) (h : j ≠ i) :
    (b.setHolder i holder).buffers[j]? = b.buffers[j]? := by
  unfold setHolder
  split
  · simp [Ne.symm h]
  · rfl

theorem setHolder_isFree (b : ArenaBlock α) (i : Nat) (hi : i < b.buffers.length) :
    (b.setHolder i none).isFree i = (b.flightOf i).isNone := by
  simp [setHolder, isFree, flightOf, hi]

theorem poolSlots_of_store {b b' : ArenaBlock α} (h : b'.store = b.store) (first : Nat) :
    b'.poolSlots first = b.poolSlots first := by
  simp [poolSlots, store_roles h]

theorem poolSlots_lt {b : ArenaBlock α} {first : Nat} {slots : List Nat}
    (hs : b.poolSlots first = some slots) {i : Nat} (hi : i ∈ slots) : i < b.buffers.length := by
  unfold poolSlots at hs
  split at hs
  · rename_i hf
    cases hs
    have hlen : b.roles.length = b.buffers.length := by simp [roles]
    have hfirst : first < b.roles.length := (List.getElem?_eq_some_iff.mp hf).1
    have hnext : ∀ rs : List SlotRole, nextSlots rs ≤ rs.length := by
      intro rs
      induction rs with
      | nil => simp [nextSlots]
      | cons r rest ih => cases r <;> simp [nextSlots] <;> omega
    have hdrop := hnext (b.roles.drop (first + 1))
    simp only [List.length_drop] at hdrop
    simp only [List.mem_range'_1] at hi
    omega
  · cases hs

/-- Acquiring allocates nothing and leases a slot of the pool that no lease
held: a held slot is never leased again. -/
theorem poolAcquire_some {b b' : ArenaBlock α} {first holder i : Nat}
    (h : b.poolAcquire first holder = some (some (b', i))) :
    b'.store = b.store ∧ (∃ slots, b.poolSlots first = some slots ∧ i ∈ slots) ∧
      b.isFree i = true ∧ b'.holderOf i = some holder ∧
      ∀ j, j ≠ i → b'.buffers[j]? = b.buffers[j]? := by
  unfold poolAcquire at h
  cases hs : b.poolSlots first with
  | none => simp [hs] at h
  | some slots =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      cases hf : slots.find? b.isFree with
      | none => simp [hf] at h
      | some k =>
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hmem := List.mem_of_find?_eq_some hf
          refine ⟨setHolder_store _ _ _, ⟨slots, rfl, hmem⟩, List.find?_some hf,
            setHolder_holderOf _ _ _ (poolSlots_lt hs hmem), fun j hj => setHolder_other _ _ hj⟩

/-- Acquiring answers that every slot is leased exactly when no slot of the
pool is free, and then changes nothing. -/
theorem poolAcquire_exhausted {b : ArenaBlock α} {first holder : Nat} {slots : List Nat}
    (hs : b.poolSlots first = some slots) :
    b.poolAcquire first holder = some none ↔ ∀ i ∈ slots, b.isFree i = false := by
  simp [poolAcquire, hs, List.find?_eq_none]

theorem poolAcquire_exhausted_free {b : ArenaBlock α} {first holder : Nat} {slots : List Nat}
    (hs : b.poolSlots first = some slots) :
    b.poolAcquire first holder = some none ↔ b.poolFree first = some 0 := by
  rw [poolAcquire_exhausted hs]
  simp [poolFree, hs, List.filter_eq_nil_iff]

/-- A returned slot is held by no lease, and it is free unless a host
operation still works with it. -/
theorem poolRelease_some {b b' : ArenaBlock α} {i : Nat} (h : b.poolRelease i = some b') :
    b'.store = b.store ∧ b'.isFree i = (b.flightOf i).isNone ∧ b'.holderOf i = none ∧
      (b.holderOf i).isSome := by
  unfold poolRelease at h
  split at h
  · rename_i buf hbuf
    split at h
    · rename_i hc
      cases h
      have hi := (List.getElem?_eq_some_iff.mp hbuf).1
      refine ⟨setHolder_store _ _ _, setHolder_isFree _ _ hi, setHolder_holderOf _ _ _ hi, ?_⟩
      simp [holderOf, hbuf, hc.2]
    · cases h
  · cases h

/-- A leased slot is released once: releasing it again is refused. -/
theorem poolRelease_twice {b b' : ArenaBlock α} {i : Nat} (h : b.poolRelease i = some b') :
    b'.poolRelease i = none := by
  have hfree := (poolRelease_some h).2.2.1
  unfold poolRelease
  unfold holderOf at hfree
  split
  · rename_i buf hbuf
    simp only [hbuf, Option.bind_eq_bind, Option.bind_some] at hfree
    simp [hfree]
  · rfl

/-- While a slot of the pool is free, the next acquisition succeeds. -/
theorem free_then_acquire {b : ArenaBlock α} {first i : Nat} (holder : Nat) {slots : List Nat}
    (hs : b.poolSlots first = some slots) (hi : i ∈ slots) (hfree : b.isFree i = true) :
    ∃ b' j, b.poolAcquire first holder = some (some (b', j)) := by
  have hsome : (slots.find? b.isFree).isSome := List.find?_isSome.mpr ⟨i, hi, hfree⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨b.setHolder j (some holder), j, by simp [poolAcquire, hs, hj]⟩

/-- After a slot of the pool is returned, the next acquisition succeeds. A
slot in flight comes back later (`complete_then_acquire`). -/
theorem release_then_acquire {b b' : ArenaBlock α} {first i holder : Nat} {slots : List Nat}
    (hs : b.poolSlots first = some slots) (hi : i ∈ slots) (hf : b.flightOf i = none)
    (h : b.poolRelease i = some b') :
    ∃ b'' j, b'.poolAcquire first holder = some (some (b'', j)) := by
  obtain ⟨hstore, hfree, -⟩ := poolRelease_some h
  exact free_then_acquire holder (by rw [poolSlots_of_store hstore, hs]) hi (by rw [hfree, hf]; rfl)

theorem reclaimHolder_store (b : ArenaBlock α) (holder : Nat) :
    (b.reclaimHolder holder).store = b.store := by
  simp only [store, reclaimHolder, List.map_map, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro buf _
  by_cases h : buf.holder = some holder <;> simp [h]

/-- The close of `holder` leaves no slot leased to it and every other lease
as it was. -/
theorem reclaimHolder_holderOf (b : ArenaBlock α) (holder i : Nat) :
    (b.reclaimHolder holder).holderOf i =
      if b.holderOf i = some holder then none else b.holderOf i := by
  rcases Nat.lt_or_ge i b.buffers.length with hi | hi
  · by_cases h : b.buffers[i].holder = some holder <;> simp [holderOf, reclaimHolder, hi, h]
  · simp [holderOf, reclaimHolder, hi]

/-- Each slot is returned once: a second reclaim changes nothing. -/
theorem reclaimHolder_once (b : ArenaBlock α) (holder : Nat) :
    (b.reclaimHolder holder).reclaimHolder holder = b.reclaimHolder holder := by
  simp only [reclaimHolder, List.map_map, ArenaBlock.mk.injEq, true_and, and_true]
  apply List.map_congr_left
  intro buf _
  by_cases h : buf.holder = some holder <;> simp [h]

/-- After the close of the holder of a slot, the next acquisition succeeds.
A slot in flight comes back later (`complete_then_acquire`). -/
theorem reclaim_then_acquire {b : ArenaBlock α} {first i holder holder' : Nat}
    {slots : List Nat} (hs : b.poolSlots first = some slots) (hi : i ∈ slots)
    (hf : b.flightOf i = none) (hh : b.holderOf i = some holder) :
    ∃ b'' j, (b.reclaimHolder holder).poolAcquire first holder' = some (some (b'', j)) := by
  refine free_then_acquire holder' (by rw [poolSlots_of_store (reclaimHolder_store b holder), hs]) hi ?_
  have hlt := poolSlots_lt hs hi
  have hbuf : b.buffers[i]? = some b.buffers[i] := List.getElem?_eq_getElem hlt
  have hh' : b.buffers[i].holder = some holder := by simpa [holderOf, hbuf] using hh
  have hf' : b.buffers[i].flight = none := by simpa [flightOf, hbuf] using hf
  simp [isFree, reclaimHolder, hbuf, hh', hf']

theorem poolCost_offset (offset align payload n : Nat) :
    offset ≤ (poolCost offset align payload n).1 ∧
      (poolCost offset align payload n).2 + offset =
        slotBytes + (poolCost offset align payload n).1 + slotBytes * n := by
  induction n with
  | zero => simp [poolCost]
  | succ n ih =>
      simp only [poolCost, slotBytes] at ih ⊢
      constructor <;> omega

theorem addSlots_fields (b : ArenaBlock α) (align width count : Nat) (fill : α) (n : Nat) :
    (addSlots b align width count fill n).budget = b.budget ∧
      (addSlots b align width count fill n).offset = (poolCost b.offset align (count * width) n).1 ∧
      (addSlots b align width count fill n).requests = b.requests + n := by
  induction n with
  | zero => simp [addSlots, poolCost]
  | succ n ih =>
      obtain ⟨hb, ho, hr⟩ := ih
      simp only [addSlots, poolCost, hb, ho, hr]
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega

/-- A pool request whose cost fits is granted, and one that does not is
refused. -/
theorem reservePool_isSome (b : ArenaBlock α) {align code count slots width : Nat} (fill : α)
    (hw : elementWidth code = some width) :
    (b.reservePool align code count slots fill).isSome ↔
      0 < slots ∧ validAlign align width = true ∧
        (poolCost b.offset align (count * width) slots).2 ≤ b.remaining := by
  unfold reservePool
  rw [hw]
  split <;> simp_all

/-- A granted pool costs exactly its slot record and its slots, and stays
within the budget; its first slot follows the buffers before it. -/
theorem reservePool_some {b b' : ArenaBlock α} {align code count slots width first : Nat}
    {fill : α} (hw : elementWidth code = some width)
    (h : b.reservePool align code count slots fill = some (b', first)) :
    b'.budget = b.budget ∧
      b'.used = b.used + (poolCost b.offset align (count * width) slots).2 ∧ b'.Fits ∧
      first = b.buffers.length := by
  unfold reservePool at h
  by_cases hc : 0 < slots ∧ validAlign align width = true ∧
      (poolCost b.offset align (count * width) slots).2 ≤ b.remaining
  · simp only [hw, hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hb, ho, hr⟩ := addSlots_fields { b with requests := b.requests + 1 } align width
      count fill slots
    generalize addSlots { b with requests := b.requests + 1 } align width count fill slots = B
      at hb ho hr ⊢
    dsimp only at hb ho hr
    obtain ⟨hge, hcost⟩ := poolCost_offset b.offset align (count * width) slots
    have hle : (poolCost b.offset align (count * width) slots).2 ≤
        b.budget - (b.offset + slotBytes * b.requests) := hc.2.2
    simp only [slotBytes] at hle hcost
    refine ⟨hb, ?_, ?_, rfl⟩
    · simp only [used, ho, hr, slotBytes]
      omega
    · simp only [Fits, used, ho, hr, hb, slotBytes]
      omega
  · simp [hw, hc] at h

end ArenaBlock

end Flick.MemoryMachine
