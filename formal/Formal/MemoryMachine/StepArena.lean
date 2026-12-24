import Formal.MemoryMachine.StepBase

/-!
# Budgeted Arena Operations

The `Arena.make_in` family: an arena with a block (`ArenaBlock`) that its
owner keeps among its arenas, so the owner's close retires it after the
finalizers, on every exit path, like the other arenas. While the arena is
live, a request charges its block or is refused with nothing changed, and a
write replaces one element without allocating. An operation on a retired
arena, or one whose owner closed, is a read after close (G002), as for
`arenaGet`.

The reason a location cannot be allocated in is target-decided, so
`support` asks the host oracle. The machine allocates in managed memory
alone (location 0), as the VM does: `makeIn` refuses every other location
and a budget below one byte, as every target does.
`Option` and `Result` values are tagged objects in declaration order
(`None`/`Err` 0, `Some`/`Ok` 1).

A buffer pool is the view of its first slot, and a lease is the view of
the slot it holds. Acquiring leases a slot to the current owner, which must
be open; releasing a slot no lease holds is a defect, as on the VM. The
owner's close returns its leases (`State.reclaimLeases`).

A static area is a pool of one slot in a block of exactly its cost
(`ArenaBlock.staticBlock`), held by the root owner, so it lasts until the
program ends; the area is the view of its slot.
-/

namespace Flick.MemoryMachine

/-- The owner and record of arena `aid` while it admits operations. -/
def State.liveArena (s : State) (aid : ArenaId) : Option (OwnerRecord × ArenaRecord) :=
  match s.owners.find? (fun o => o.arenas.any (fun a => a.id == aid)) with
  | none => none
  | some o =>
      match o.arenas.find? (fun a => a.id == aid) with
      | none => none
      | some ar => if o.phase == .closed || ar.retired then none else some (o, ar)

/-- Replaces the record of arena `ar.id` in its owner `o`. -/
def State.setArena (s : State) (o : OwnerRecord) (ar : ArenaRecord) : State :=
  s.setOwner { o with arenas := ar :: o.arenas.filter (fun x => x.id != ar.id) }

/-- The owner every execution starts in, which closes when it ends. -/
def rootOwner : OwnerId := 0

/-- The location code `makeIn` allocates in: managed memory. -/
def managedLocation : Int := 0

/-- The host request that decides whether a location can be allocated in. -/
def supportTag : Nat := 3000

def arenaFault (s : State) (vals : List Val) : State :=
  { s with heap := s.heap.dropVals dropFuelConst vals }.halt (.fault .typeError)

def arenaClosed (s : State) (vals : List Val) : State :=
  { s with heap := s.heap.dropVals dropFuelConst vals }.enterUnwind (.die .arenaClosed)

/-- Stores a tagged object of `tag` with `fields` into `binding`. -/
def storeTagged (s : State) (f : Frame) (rest : List Frame) (binding : Local)
    (tag : Nat) (fields : List Val) : State :=
  let (h, v) := s.heap.alloc (.tagged tag fields.length fields none)
  storeTop { s with heap := h } f rest binding v

/-- The two integers of a pair, held inline or on the heap. -/
def pairInts (h : Heap) : Val → Option (Int × Int)
  | .agg _ _ [.int a, .int b] => some (a, b)
  | .obj id =>
      match h.get id with
      | some ⟨_, .tagged _ _ [.int a, .int b] _⟩ => some (a, b)
      | _ => none
  | _ => none

/-- Continues with the block of live arena `aid`. -/
def withBlock (s : State) (vals : List Val) (aid : ArenaId)
    (k : OwnerRecord → ArenaRecord → ArenaBlock Val → State) : State :=
  match s.liveArena aid with
  | none => arenaClosed s vals
  | some (o, ar) =>
      match ar.block with
      | none => arenaFault s vals
      | some blk => k o ar blk

/-- Continues with buffer `i` of the block of live arena `aid`. -/
def withBuffer (s : State) (vals : List Val) (aid : ArenaId) (i : Nat)
    (k : OwnerRecord → ArenaRecord → ArenaBlock Val → ArenaBuffer Val → State) : State :=
  withBlock s vals aid fun o ar blk =>
    match blk.buffers[i]? with
    | none => arenaFault s vals
    | some buf => k o ar blk buf

/-- The state after a budgeted arena operation other than `support`. -/
def arenaNext (s : State) (f : Frame) (rest : List Frame) (binding : Local)
    (op : ArenaOp) (vals : List Val) : State :=
  let ret := fun (s' : State) (v : Val) => storeTop s' f rest binding v
  match op, vals with
  | .makeIn, [.int code, .int budget] =>
      match s.getOwner s.currentOwner with
      | none => s.enterUnwind (.die .arenaOwnerClosed)
      | some o =>
          if o.phase == .closed then s.enterUnwind (.die .arenaOwnerClosed)
          else if code = managedLocation ∧ 0 < budget then
            let aid := s.nextArena
            let ar : ArenaRecord := ⟨aid, [], false, some (.fresh budget.toNat)⟩
            let s1 := { s.setOwner { o with arenas := o.arenas ++ [ar] } with nextArena := aid + 1 }
            storeTagged s1 f rest binding 1 [.arena aid]
          else storeTagged s f rest binding 0 []
  | .remaining, [.arena aid] =>
      withBlock s vals aid fun _ _ blk => ret s (.int blk.remaining)
  | .offset, [.arena aid] =>
      withBlock s vals aid fun _ _ blk => ret s (.int blk.offset)
  | .place, [.arena aid, x] =>
      withBlock s vals aid fun o ar blk =>
        match blk.reserveSlot with
        | some blk' =>
            let s1 := s.setArena o { ar with slots := ar.slots ++ [x], block := some blk' }
            storeTagged s1 f rest binding 1 [.arenaView aid ar.slots.length]
        | none => storeTagged s f rest binding 0 [x]
  | .bufferIn, [.arena aid, .int spec, .int count, fill] =>
      withBlock s vals aid fun o ar blk =>
        if spec < 0 ∨ count < 0 then arenaFault s vals
        else
          match blk.reserveBuffer (spec.toNat / 8) (spec.toNat % 8) count.toNat fill with
          | some (blk', i) =>
              let held := (List.replicate count.toNat fill).foldl
                (fun h x => h.dupVal dropFuelConst x) s.heap
              let s1 := { s.setArena o { ar with block := some blk' } with
                heap := held.dropVal dropFuelConst fill }
              storeTagged s1 f rest binding 1 [.arenaView aid i]
          | none =>
              storeTagged { s with heap := s.heap.dropVal dropFuelConst fill } f rest binding 0 []
  | .capacity, [.arenaView aid i] =>
      withBuffer s vals aid i fun _ _ _ buf => ret s (.int buf.elements.length)
  | .alignment, [.arenaView aid i] =>
      withBuffer s vals aid i fun _ _ _ buf => ret s (.int (startAlignment buf.start))
  | .read, [.arenaView aid i, .int k] =>
      withBlock s vals aid fun _ _ blk =>
        if k < 0 then arenaFault s vals
        else
          match blk.read i k.toNat with
          | some x => ret { s with heap := s.heap.dupVal dropFuelConst x } x
          | none => arenaFault s vals
  | .write, [.arenaView aid i, .int k, x] =>
      withBlock s vals aid fun o ar blk =>
        if k < 0 then arenaFault s vals
        else
          match blk.write i k.toNat x with
          | some (blk', old) =>
              ret { s.setArena o { ar with block := some blk' } with
                heap := s.heap.dropVal dropFuelConst old } .unit
          | none => arenaFault s vals
  | .elements, [.arenaView aid i] =>
      withBuffer s vals aid i fun _ _ _ buf =>
        let xs := buf.elements
        let held := xs.foldl (fun h x => h.dupVal dropFuelConst x) s.heap
        let (h, v) := held.alloc (.tagged 0 xs.length xs none)
        ret { s with heap := h } v
  | .poolMake, [.arena aid, .int spec, shape, fill] =>
      match pairInts s.heap shape with
      | none => arenaFault s vals
      | some (count, slots) =>
      withBlock s vals aid fun o ar blk =>
        if spec < 0 ∨ count < 0 ∨ slots < 0 then arenaFault s vals
        else
          let h0 := s.heap.dropVal dropFuelConst shape
          match blk.reservePool (spec.toNat / 8) (spec.toNat % 8) count.toNat slots.toNat fill with
          | some (blk', first) =>
              let held := (List.replicate (count.toNat * slots.toNat) fill).foldl
                (fun h x => h.dupVal dropFuelConst x) h0
              let s1 := { s.setArena o { ar with block := some blk' } with
                heap := held.dropVal dropFuelConst fill }
              storeTagged s1 f rest binding 1 [.arenaView aid first]
          | none =>
              storeTagged { s with heap := h0.dropVal dropFuelConst fill } f rest binding 0 []
  | .poolFree, [.arenaView aid first] =>
      withBlock s vals aid fun _ _ blk =>
        match blk.poolFree first with
        | some n => ret s (.int n)
        | none => arenaFault s vals
  | .poolAcquire, [.arenaView aid first]
  | .poolAcquireZeroed, [.arenaView aid first] =>
      match s.getOwner s.currentOwner with
      | none => s.enterUnwind (.die .arenaOwnerClosed)
      | some holder =>
          if holder.phase == .closed then s.enterUnwind (.die .arenaOwnerClosed)
          else
            withBlock s vals aid fun o ar blk =>
              match blk.poolAcquire first s.currentOwner with
              | some (some (blk', i)) =>
                  let blk' := if op == .poolAcquireZeroed then blk'.startZeroed i (.int 0) else blk'
                  storeTagged (s.setArena o { ar with block := some blk' }) f rest binding 1
                    [.arenaView aid i]
              | some none => storeTagged s f rest binding 0 []
              | none => arenaFault s vals
  | .poolRelease, [.arenaView aid i] =>
      withBlock s vals aid fun o ar blk =>
        match blk.poolRelease i with
        | some blk' => ret (s.setArena o { ar with block := some (blk'.finishLease i (.int 0)) }) .unit
        | none => s.enterUnwind (.die .leaseNotHeld)
  | .staticArea, [.int spec, .int count, fill] =>
      match s.getOwner rootOwner with
      | none => s.enterUnwind (.die .arenaOwnerClosed)
      | some o =>
          if o.phase == .closed then s.enterUnwind (.die .arenaOwnerClosed)
          else if spec < 0 ∨ count < 0 then arenaFault s vals
          else
            match ArenaBlock.staticBlock (spec.toNat / 8) (spec.toNat % 8) count.toNat fill with
            | none => arenaFault s vals
            | some (blk, first) =>
                let aid := s.nextArena
                let held := (List.replicate count.toNat fill).foldl
                  (fun h x => h.dupVal dropFuelConst x) s.heap
                let ar : ArenaRecord := ⟨aid, [], false, some blk⟩
                let s1 := { s.setOwner { o with arenas := o.arenas ++ [ar] } with
                  nextArena := aid + 1, heap := held.dropVal dropFuelConst fill }
                ret s1 (.arenaView aid first)
  | _, _ => arenaFault s vals

/-- Executes one budgeted arena operation. -/
def stepArena (s : State) (f : Frame) (rest : List Frame) (binding : Local)
    (op : ArenaOp) (vals : List Val) : StepAction :=
  match op, vals with
  | .support, [.int _] =>
      .host .op_intrinsic ⟨supportTag, false, vals⟩ (applyHostResp s f rest binding)
  | _, _ => .pure .op_intrinsic (arenaNext s f rest binding op vals)

theorem stepArena_not_stuck (s : State) (f : Frame) (rest : List Frame) (binding : Local)
    (op : ArenaOp) (vals : List Val) : stepArena s f rest binding op vals ≠ .stuck := by
  unfold stepArena
  split <;> intro h <;> cases h

/-- A write to a retired arena, or one whose owner closed, is a read after
close (G002). -/
theorem write_after_close {s : State} {f : Frame} {rest : List Frame} {binding : Local}
    {aid i : Nat} {k : Int} {x : Val} (h : s.liveArena aid = none) :
    stepArena s f rest binding .write [.arenaView aid i, .int k, x] =
      .pure .op_intrinsic (arenaClosed s [.arenaView aid i, .int k, x]) := by
  simp [stepArena, arenaNext, withBlock, h]

theorem read_after_close {s : State} {f : Frame} {rest : List Frame} {binding : Local}
    {aid i : Nat} {k : Int} (h : s.liveArena aid = none) :
    stepArena s f rest binding .read [.arenaView aid i, .int k] =
      .pure .op_intrinsic (arenaClosed s [.arenaView aid i, .int k]) := by
  simp [stepArena, arenaNext, withBlock, h]

/-- A write replaces one element of a live buffer and only drops the old
one: it allocates nothing, and the block keeps its budget, offset and
request count (`ArenaBlock.write_keeps_budget`). -/
theorem write_step {s : State} {f : Frame} {rest : List Frame} {binding : Local}
    {aid i : Nat} {k : Int} {x old : Val} {o : OwnerRecord} {ar : ArenaRecord}
    {blk blk' : ArenaBlock Val}
    (hl : s.liveArena aid = some (o, ar)) (hb : ar.block = some blk) (hk : 0 ≤ k)
    (hw : blk.write i k.toNat x = some (blk', old)) :
    stepArena s f rest binding .write [.arenaView aid i, .int k, x] =
      .pure .op_intrinsic (storeTop { s.setArena o { ar with block := some blk' } with
        heap := s.heap.dropVal dropFuelConst old } f rest binding .unit) := by
  have hk' : ¬ k < 0 := by omega
  simp [stepArena, arenaNext, withBlock, hl, hb, hk', hw]

/-- A refused buffer request stores `None` and leaves every owner, so every
arena's contents and budget, as they were. -/
theorem refused_buffer_keeps_owners {s : State} {f : Frame} {rest : List Frame}
    {binding : Local} {aid : Nat} {spec count : Int} {fill : Val} {o : OwnerRecord}
    {ar : ArenaRecord} {blk : ArenaBlock Val}
    (hl : s.liveArena aid = some (o, ar)) (hb : ar.block = some blk)
    (hn : 0 ≤ spec ∧ 0 ≤ count)
    (hr : blk.reserveBuffer (spec.toNat / 8) (spec.toNat % 8) count.toNat fill = none) :
    stepArena s f rest binding .bufferIn [.arena aid, .int spec, .int count, fill] =
      .pure .op_intrinsic
        (storeTagged { s with heap := s.heap.dropVal dropFuelConst fill } f rest binding 0 []) := by
  have hn' : ¬ (spec < 0 ∨ count < 0) := by omega
  simp [stepArena, arenaNext, withBlock, hl, hb, hn', hr]

/-- A refused slot hands the value back in `Err` and leaves every owner as
it was. -/
theorem refused_place_keeps_owners {s : State} {f : Frame} {rest : List Frame}
    {binding : Local} {aid : Nat} {x : Val} {o : OwnerRecord} {ar : ArenaRecord}
    {blk : ArenaBlock Val}
    (hl : s.liveArena aid = some (o, ar)) (hb : ar.block = some blk)
    (hr : blk.reserveSlot = none) :
    stepArena s f rest binding .place [.arena aid, x] =
      .pure .op_intrinsic (storeTagged s f rest binding 0 [x]) := by
  simp [stepArena, arenaNext, withBlock, hl, hb, hr]

end Flick.MemoryMachine
