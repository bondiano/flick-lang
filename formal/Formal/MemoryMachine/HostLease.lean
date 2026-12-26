import Formal.MemoryMachine.Unwind

/-!
# Leases in the Hands of the Host

A host function that got a lease may go on working with the slot after the
program stopped waiting for it. `handOver` starts such an operation on a
leased slot under a generation no operation of the block had before, and
`complete` ends it. The program can return the lease in between, by itself or
because its owner closes, and then the slot is held by no lease, yet it is
not free. Received elements stand for the bytes the VM writes.

No transition of the machine starts a host operation: the host does, between
two steps. So the theorems here are about any mix of the block's transitions
with the two of the host (`Transition`, `Run`):

- a slot in flight is never leased (`acquire_not_in_flight`), and only its
  completion ends the flight (`Transition.keeps_flight`);
- an ended operation stays refused in every later state (`ended_forever`),
  as is a handle of another arena or another VM (`ArenaRecord.complete_other`);
- after the completion of a returned slot the next acquisition succeeds
  (`complete_then_acquire`);
- a closed arena keeps its block exactly while an operation goes on, and
  drops it once (`retire_block`, `ArenaRecord.complete_closed`).
-/

namespace Flick.MemoryMachine

namespace ArenaBlock

variable {α : Type}

/-- Lets a host operation work with leased slot `i`, or `none` when the slot
is not leased or an operation works with it already. -/
def handOver (b : ArenaBlock α) (i : Nat) : Option (ArenaBlock α × Nat) :=
  match b.buffers[i]? with
  | some buf =>
      if buf.holder.isSome ∧ buf.flight = none then
        some ({ b with
                generation := b.generation + 1
                buffers := b.buffers.set i { buf with flight := some (b.generation + 1) } },
              b.generation + 1)
      else none
  | none => none

/-- Ends operation `g` on slot `i`, which wrote `received` to its start. The
elements of a returned lease stay as they are. `none` when no such operation
goes on. -/
def complete (b : ArenaBlock α) (i g : Nat) (received : List α) : Option (ArenaBlock α) :=
  match b.buffers[i]? with
  | some buf =>
      if buf.flight = some g ∧ received.length ≤ buf.elements.length then
        some { b with buffers := b.buffers.set i { buf with
          flight := none
          elements := if buf.holder.isSome then received ++ buf.elements.drop received.length
            else buf.elements } }
      else none
  | none => none

/-- A slot in flight is not free, whether or not its lease went back. -/
theorem flight_not_free {b : ArenaBlock α} {i g : Nat} (h : b.flightOf i = some g) :
    b.isFree i = false := by
  unfold flightOf at h
  unfold isFree
  cases hb : b.buffers[i]? with
  | none => rfl
  | some buf => simp_all

/-- A slot in flight is never leased again. -/
theorem acquire_not_in_flight {b b' : ArenaBlock α} {first holder i : Nat}
    (h : b.poolAcquire first holder = some (some (b', i))) : b.flightOf i = none := by
  have hfree := (poolAcquire_some h).2.2.1
  cases hf : b.flightOf i with
  | none => rfl
  | some g => simp [flight_not_free hf] at hfree

theorem set_flightOf (b : ArenaBlock α) {i : Nat} (buf : ArenaBuffer α) (g : Nat)
    (hi : i < b.buffers.length) (j : Nat) :
    ({ b with generation := g, buffers := b.buffers.set i buf } : ArenaBlock α).flightOf j =
      if i = j then buf.flight else b.flightOf j := by
  by_cases h : i = j
  · subst h; simp [flightOf, hi]
  · simp [flightOf, h]

/-- An operation starts on a leased slot no operation works with, under a new
generation, and changes no element, lease or budget. -/
theorem handOver_some {b b' : ArenaBlock α} {i g : Nat} (h : b.handOver i = some (b', g)) :
    b'.store = b.store ∧ (b.holderOf i).isSome ∧ (∀ j, b'.holderOf j = b.holderOf j) ∧
      b.flightOf i = none ∧ g = b.generation + 1 ∧ b'.generation = g ∧
      ∀ j, b'.flightOf j = if i = j then some g else b.flightOf j := by
  unfold handOver at h
  split at h
  · rename_i buf hbuf
    split at h
    · rename_i hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hbuf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by simp [holderOf, hbuf, hc.1], ?_, by simp [flightOf, hbuf, hc.2], rfl, rfl,
        set_flightOf b _ _ hi⟩
      · simp only [store, Prod.mk.injEq, true_and]
        apply List.ext_getElem?
        intro j
        by_cases hj : i = j
        · subst hj; simp [hi]
        · simp [hj]
      · intro j
        by_cases hj : i = j
        · subst hj; simp [holderOf, hi]
        · simp [holderOf, hj]
    · cases h
  · cases h

/-- A completion ends the flight of its slot and no other. -/
theorem complete_some {b b' : ArenaBlock α} {i g : Nat} {received : List α}
    (h : b.complete i g received = some b') :
    b.flightOf i = some g ∧ i < b.buffers.length ∧ b'.generation = b.generation ∧
      b'.roles = b.roles ∧ (∀ j, b'.holderOf j = b.holderOf j) ∧
      ∀ j, b'.flightOf j = if i = j then none else b.flightOf j := by
  unfold complete at h
  split at h
  · rename_i buf hbuf
    split at h
    · rename_i hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hbuf
      cases h
      refine ⟨by simp [flightOf, hbuf, hc.1], hi, rfl, ?_, ?_, set_flightOf b _ b.generation hi⟩
      · simp only [roles]
        apply List.ext_getElem?
        intro j
        by_cases hj : i = j
        · subst hj; simp [hi]
        · simp [hj]
      · intro j
        by_cases hj : i = j
        · subst hj; simp [holderOf, hi]
        · simp [holderOf, hj]
    · cases h
  · cases h

/-- What comes back after the lease did is dropped. -/
theorem complete_returned {b b' : ArenaBlock α} {i g : Nat} {received : List α}
    (h : b.complete i g received = some b') (hr : b.holderOf i = none) : b'.store = b.store := by
  unfold complete at h
  split at h
  · rename_i buf hbuf
    split at h
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hbuf
      have hh : b.buffers[i].holder = none := by simpa [holderOf, hbuf] using hr
      cases h
      simp only [store, Prod.mk.injEq, true_and]
      apply List.ext_getElem?
      intro j
      by_cases hj : i = j
      · subst hj; simp [hi, hh]
      · simp [hj]
    · cases h
  · cases h

/-- After the operation on a returned slot ends, the next acquisition
succeeds. -/
theorem complete_then_acquire {b b' : ArenaBlock α} {first i g holder : Nat} {slots : List Nat}
    {received : List α} (hs : b.poolSlots first = some slots) (hi : i ∈ slots)
    (hr : b.holderOf i = none) (h : b.complete i g received = some b') :
    ∃ b'' j, b'.poolAcquire first holder = some (some (b'', j)) := by
  obtain ⟨-, hlt, -, hroles, hholder, hflight⟩ := complete_some h
  have hs' : b'.poolSlots first = some slots := by simpa [poolSlots, hroles] using hs
  refine free_then_acquire holder hs' hi ?_
  have hlt' := poolSlots_lt hs' hi
  have hbuf : b'.buffers[i]? = some b'.buffers[i] := List.getElem?_eq_getElem hlt'
  have hh : b'.buffers[i].holder = none := by
    have := (hholder i).trans hr
    simpa [holderOf, hbuf] using this
  have hf : b'.buffers[i].flight = none := by simpa [flightOf, hbuf] using hflight i
  simp [isFree, hbuf, hh, hf]

/-- The transition starts and ends no host operation. -/
def SameFlights (b b' : ArenaBlock α) : Prop :=
  b'.generation = b.generation ∧ ∀ i, b'.flightOf i = b.flightOf i

theorem sameFlights_map (b : ArenaBlock α) (f : ArenaBuffer α → ArenaBuffer α)
    (hf : ∀ buf, (f buf).flight = buf.flight) :
    SameFlights b { b with buffers := b.buffers.map f } := by
  refine ⟨rfl, fun i => ?_⟩
  cases h : b.buffers[i]? <;> simp [flightOf, h, hf]

theorem sameFlights_modify (b : ArenaBlock α) (k : Nat) (f : ArenaBuffer α → ArenaBuffer α)
    (hf : ∀ buf, (f buf).flight = buf.flight) :
    SameFlights b { b with buffers := b.buffers.modify k f } := by
  refine ⟨rfl, fun i => ?_⟩
  cases h : b.buffers[i]? <;> by_cases hk : k = i <;> simp [flightOf, h, hk, hf]

theorem sameFlights_append (b b' : ArenaBlock α) (buf : ArenaBuffer α)
    (hg : b'.generation = b.generation) (hb : b'.buffers = b.buffers ++ [buf])
    (hf : buf.flight = none) : SameFlights b b' := by
  refine ⟨hg, fun i => ?_⟩
  rcases Nat.lt_trichotomy i b.buffers.length with hi | hi | hi
  · simp [flightOf, hb, List.getElem?_append_left hi]
  · subst hi; simp [flightOf, hb, hf]
  · have h1 : b.buffers.length ≤ i := by omega
    have h2 : (b.buffers ++ [buf]).length ≤ i := by simp; omega
    simp [flightOf, hb, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem SameFlights.trans {a b c : ArenaBlock α} (h : SameFlights a b) (h' : SameFlights b c) :
    SameFlights a c :=
  ⟨h'.1.trans h.1, fun i => (h'.2 i).trans (h.2 i)⟩

theorem setHolder_sameFlights (b : ArenaBlock α) (k : Nat) (holder : Option Nat) :
    SameFlights b (b.setHolder k holder) := by
  unfold setHolder
  split
  · rename_i buf hbuf
    have hk := (List.getElem?_eq_some_iff.mp hbuf).1
    refine ⟨rfl, fun i => ?_⟩
    have := set_flightOf b { buf with holder } b.generation hk i
    by_cases hi : k = i
    · subst hi; simpa [flightOf, hbuf] using this
    · simpa [hi] using this
  · exact ⟨rfl, fun _ => rfl⟩

theorem addSlots_sameFlights (b : ArenaBlock α) (align width count : Nat) (fill : α) (n : Nat) :
    SameFlights b (addSlots b align width count fill n) := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih => exact ih.trans (sameFlights_append _ _ _ rfl rfl rfl)

/-- Every transition of a block: those of the program and of closing owners,
and the two of the host. -/
inductive Transition (b : ArenaBlock α) : ArenaBlock α → Prop where
  | reserveSlot {b'} (h : b.reserveSlot = some b') : Transition b b'
  | reserveBuffer {b' align code count fill i}
      (h : b.reserveBuffer align code count fill = some (b', i)) : Transition b b'
  | reservePool {b' align code count slots fill first}
      (h : b.reservePool align code count slots fill = some (b', first)) : Transition b b'
  | write {b' i k x old} (h : b.write i k x = some (b', old)) : Transition b b'
  | acquire {b' first holder i} (h : b.poolAcquire first holder = some (some (b', i))) :
      Transition b b'
  | release {b' i} (h : b.poolRelease i = some b') : Transition b b'
  | reclaim (holder) : Transition b (b.reclaimHolder holder)
  | startZeroed (i zero) : Transition b (b.startZeroed i zero)
  | finishLease (i zero) : Transition b (b.finishLease i zero)
  | clearHeld (holder zero) : Transition b (b.clearHeld holder zero)
  | handOver {b' i g} (h : b.handOver i = some (b', g)) : Transition b b'
  | complete {b' i g received} (h : b.complete i g received = some b') : Transition b b'

theorem clearOnReturn_flight (zero : α) (buf : ArenaBuffer α) :
    (clearOnReturn zero buf).flight = buf.flight := by
  unfold clearOnReturn; split <;> rfl

/-- A transition starts one operation, ends one, or does neither. -/
theorem Transition.cases_flight {b b' : ArenaBlock α} (t : Transition b b') :
    SameFlights b b' ∨ (∃ i g, b.handOver i = some (b', g)) ∨
      ∃ i g received, b.complete i g received = some b' := by
  cases t with
  | handOver h => exact .inr (.inl ⟨_, _, h⟩)
  | complete h => exact .inr (.inr ⟨_, _, _, h⟩)
  | reserveSlot h =>
      unfold ArenaBlock.reserveSlot at h
      split at h <;> cases h
      exact .inl ⟨rfl, fun _ => rfl⟩
  | reserveBuffer h =>
      unfold ArenaBlock.reserveBuffer at h
      split at h
      · cases h
      · split at h <;> cases h
        exact .inl (sameFlights_append _ _ _ rfl rfl rfl)
  | reservePool h =>
      unfold ArenaBlock.reservePool at h
      split at h
      · cases h
      · split at h <;> cases h
        exact .inl (addSlots_sameFlights { b with requests := b.requests + 1 } _ _ _ _ _)
  | @write _ i k x _ h =>
      unfold ArenaBlock.write at h
      split at h
      · cases h
      · rename_i buf hbuf
        split at h <;> cases h
        have hi := (List.getElem?_eq_some_iff.mp hbuf).1
        refine .inl ⟨rfl, fun j => ?_⟩
        have := set_flightOf b { buf with elements := buf.elements.set k x } b.generation hi j
        by_cases hj : i = j
        · subst hj; simpa [flightOf, hbuf] using this
        · simpa [hj] using this
  | @acquire _ first holder _ h =>
      unfold ArenaBlock.poolAcquire at h
      cases hs : b.poolSlots first with
      | none => simp [hs] at h
      | some slots =>
          cases hf : slots.find? b.isFree with
          | none => simp [hs, hf] at h
          | some k =>
              simp only [hs, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inl (setHolder_sameFlights _ _ _)
  | release h =>
      unfold ArenaBlock.poolRelease at h
      split at h
      · split at h <;> cases h
        exact .inl (setHolder_sameFlights _ _ _)
      · cases h
  | reclaim holder => exact .inl (sameFlights_map b _ fun buf => by split <;> rfl)
  | startZeroed i zero => exact .inl (sameFlights_modify b i _ fun _ => rfl)
  | finishLease i zero => exact .inl (sameFlights_modify b i _ (clearOnReturn_flight zero))
  | clearHeld holder zero =>
      exact .inl (sameFlights_map b _ fun buf => by split <;> simp [clearOnReturn_flight])

/-- Only its own completion ends a host operation: releasing the lease,
closing its owner or acquiring other slots does not. -/
theorem Transition.keeps_flight {b b' : ArenaBlock α} {i g : Nat} (t : Transition b b')
    (h : b.flightOf i = some g) :
    b'.flightOf i = some g ∨ ∃ received, b.complete i g received = some b' := by
  rcases t.cases_flight with hs | ⟨k, g', ho⟩ | ⟨k, g', received, hc⟩
  · exact .inl ((hs.2 i).trans h)
  · obtain ⟨-, -, -, hnone, -, -, hf⟩ := handOver_some ho
    by_cases hk : k = i
    · subst hk; simp [h] at hnone
    · exact .inl (by simpa [hk, h] using hf i)
  · obtain ⟨hg, -, -, -, -, hf⟩ := complete_some hc
    by_cases hk : k = i
    · subst hk
      rw [h] at hg
      cases hg
      exact .inr ⟨received, hc⟩
    · exact .inl (by simpa [hk, h] using hf i)

/-- Any number of transitions. -/
inductive Run : ArenaBlock α → ArenaBlock α → Prop where
  | refl (b) : Run b b
  | step {a b c} : Transition a b → Run b c → Run a c

/-- Operation `g` was given out by this block and does not work with `i`. -/
def Ended (b : ArenaBlock α) (i g : Nat) : Prop := g ≤ b.generation ∧ b.flightOf i ≠ some g

theorem Transition.ended {b b' : ArenaBlock α} {i g : Nat} (t : Transition b b')
    (h : b.Ended i g) : b'.Ended i g := by
  obtain ⟨hle, hne⟩ := h
  rcases t.cases_flight with hs | ⟨k, g', ho⟩ | ⟨k, g', received, hc⟩
  · exact ⟨by rw [hs.1]; exact hle, by rw [hs.2]; exact hne⟩
  · obtain ⟨-, -, -, -, hg, hgen, hf⟩ := handOver_some ho
    refine ⟨by omega, ?_⟩
    rw [hf i]
    split
    · simp only [ne_eq, Option.some.injEq]; omega
    · exact hne
  · obtain ⟨-, -, hgen, -, -, hf⟩ := complete_some hc
    refine ⟨by omega, ?_⟩
    rw [hf i]
    split
    · simp
    · exact hne

theorem Run.ended {b c : ArenaBlock α} {i g : Nat} (r : Run b c) (h : b.Ended i g) :
    c.Ended i g := by
  induction r with
  | refl => exact h
  | step t _ ih => exact ih (t.ended h)

/-- An operation completes once: whatever happens to the block after that,
completing it again is refused, also when a later operation works with the
same slot. -/
theorem ended_forever {b b' c : ArenaBlock α} {i g : Nat} {received late : List α}
    (hg : g ≤ b.generation) (h : b.complete i g received = some b') (r : Run b' c) :
    c.complete i g late = none := by
  obtain ⟨-, -, hgen, -, -, hf⟩ := complete_some h
  have hend : b'.Ended i g := ⟨by omega, by simp [hf i]⟩
  have hc := r.ended hend
  cases hcomp : c.complete i g late with
  | none => rfl
  | some c' => exact absurd (complete_some hcomp).1 hc.2

/-- Every generation in flight was given out, so `ended_forever` applies to
each operation of a block that started empty. -/
theorem flight_le {b : ArenaBlock α} {budget : Nat} (r : Run (fresh budget) b) {i g : Nat}
    (h : b.flightOf i = some g) : g ≤ b.generation := by
  suffices H : ∀ a : ArenaBlock α, (∀ i g, a.flightOf i = some g → g ≤ a.generation) →
      Run a b → ∀ i g, b.flightOf i = some g → g ≤ b.generation from
    H _ (by simp [flightOf, fresh]) r i g h
  intro a ha r
  clear h
  induction r with
  | refl => exact ha
  | step t _ ih =>
      refine ih ‹_› ?_
      intro i g h
      rcases t.cases_flight with hs | ⟨k, g', ho⟩ | ⟨k, g', received, hc⟩
      · rw [hs.1]; exact ha i g (by rw [← hs.2]; exact h)
      · obtain ⟨-, -, -, -, hg, hgen, hf⟩ := handOver_some ho
        rw [hf i] at h
        split at h
        · cases h; omega
        · have := ha i g h; omega
      · obtain ⟨-, -, hgen, -, -, hf⟩ := complete_some hc
        rw [hf i] at h
        split at h
        · cases h
        · rw [hgen]; exact ha i g h

end ArenaBlock

/-- What the host holds: the VM and arena of the slot, and its operation. -/
structure HostLease where
  vm : Nat
  arena : ArenaId
  slot : Nat
  generation : Nat
  deriving Repr, DecidableEq

/-- Ends an operation on the block of a record. The block of a closed arena
is dropped with its last operation. -/
def ArenaRecord.complete (ar : ArenaRecord) (vm : Nat) (h : HostLease) (received : List Val) :
    Option ArenaRecord :=
  if h.vm = vm ∧ h.arena = ar.id then
    (ar.block.bind (·.complete h.slot h.generation received)).map fun b =>
      { ar with block := if ar.retired ∧ b.inFlight = false then none else some b }
  else none

/-- A lease of another VM or another arena is refused, whatever its slot and
generation are. -/
theorem ArenaRecord.complete_other {ar : ArenaRecord} {vm : Nat} {h : HostLease}
    (received : List Val) (ho : h.vm ≠ vm ∨ h.arena ≠ ar.id) :
    ar.complete vm h received = none := by
  unfold ArenaRecord.complete
  split
  · rename_i hc; rcases ho with ho | ho <;> simp [hc] at ho
  · rfl

theorem ArenaBlock.inFlight_of_flightOf {α : Type} {b : ArenaBlock α} {i g : Nat}
    (h : b.flightOf i = some g) : b.inFlight = true := by
  unfold flightOf at h
  cases hb : b.buffers[i]? with
  | none => simp [hb] at h
  | some buf =>
      simp only [inFlight, List.any_eq_true]
      exact ⟨buf, List.mem_of_getElem? hb, by simp_all⟩

/-- Closing keeps the block of an arena exactly while a host operation works
with a slot of it. -/
theorem retire_block (h : Heap) (o : OwnerRecord) :
    (retireOwnerArenas h o).2.arenas.map (fun a => (a.id, a.retired, a.block)) =
      o.arenas.map fun a => (a.id, true, a.block.filter ArenaBlock.inFlight) := by
  simp [retireOwnerArenas]

/-- A completion leaves a closed arena its block only while another operation
goes on, and once the block is dropped, every completion is refused. -/
theorem ArenaRecord.complete_closed {ar ar' : ArenaRecord} {vm : Nat} {h : HostLease}
    {received : List Val} (hr : ar.retired = true) (hc : ar.complete vm h received = some ar') :
    (∀ b, ar'.block = some b → b.inFlight = true) ∧
      (ar'.block = none → ∀ h' late, ar'.complete vm h' late = none) := by
  refine ⟨?_, fun hnone h' late => by simp [ArenaRecord.complete, hnone]⟩
  unfold ArenaRecord.complete at hc
  split at hc
  · cases hb : ar.block.bind (·.complete h.slot h.generation received) with
    | none => simp [hb] at hc
    | some b =>
        simp only [hb, Option.map_some, Option.some.injEq] at hc
        subst hc
        cases hf : b.inFlight <;> simp [hr, hf]
  · cases hc

end Flick.MemoryMachine
