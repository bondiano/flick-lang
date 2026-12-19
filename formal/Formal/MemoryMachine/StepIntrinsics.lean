import Formal.MemoryMachine.StepArena

/-!
# Intrinsic Operation Semantics (#979)

Defines `stepIntrinsic` covering every semantic class of `flick_ir::memory::Intrinsic`:
cells (`Ref*`), scopes/arenas, exceptions/defects, `Lazy`, `Layer`, cooperative
fibers, host primitives/services (via `HostOracle`), and pure primitives.
-/

namespace Flick.MemoryMachine

def faultDrop (s : State) (vals : List Val) (rule : RuleName) : StepAction :=
  .pure rule ({ s with heap := s.heap.dropVals dropFuelConst vals }.halt (.fault .typeError))

/-- A local array is an execution-owned slot. Its handles do not retain
the root. The visible fields of an input list become independently owned
slots; a snapshot retains those fields into a fresh list. List tags and
physical offsets are abstract here, as in the other list operations. -/
def applyLocalArray (op : LocalArrayOp) (vs : List Val) (h : Heap)
    (cells : List CellSlot) (next : CellId) : Option (Heap × List CellSlot × CellId × Val) := do
  let retain := fun (xs : List Val) => xs.foldl (fun hp x => hp.dupVal dropFuelConst x) h
  let make := fun (xs : List Val) =>
    ((retain xs).dropVals dropFuelConst vs, ⟨next, .unit, some xs⟩ :: cells, next + 1, Val.cell next)
  match op, vs with
  | .make, [.int n, x] =>
      guard (0 ≤ n)
      return make (List.replicate n.toNat x)
  | .fromList, [.obj id] =>
      let some ⟨_, .tagged _ n xs _⟩ := h.get id | none
      guard (n == xs.length)
      return make xs
  | _, .cell cid :: args =>
      let slot ← cells.find? (fun c => c.id == cid)
      let xs ← slot.elements
      match op, args with
      | .length, [] => return (h, cells, next, .int xs.length)
      | .load, [.int i] =>
          guard (0 ≤ i)
          let x ← xs[i.toNat]?
          return (h.dupVal dropFuelConst x, cells, next, x)
      | .store, [.int i, x] =>
          guard (0 ≤ i)
          let old ← xs[i.toNat]?
          let updated := { slot with elements := some (xs.set i.toNat x) }
          return (h.dropVal dropFuelConst old, updated :: cells.filter (fun c => c.id != cid),
            next, .unit)
      | .toList, [] =>
          let (h', out) := (retain xs).alloc (.tagged 0 xs.length xs none)
          return (h', cells, next, out)
      | _, _ => none
  | _, _ => none

/-- Writing through an alias changes the live array alone. A later copy
of a snapshot still observes the original values and length. -/
private def arraySnapshotCheck : Option (Val × Val × Val) := do
  let (h, cs, n, a) ← applyLocalArray .make [.int 2, .int 3] .empty [] 0
  let (h, cs, n, snapshot) ← applyLocalArray .toList [a] h cs n
  let (h, cs, n, _) ← applyLocalArray .store [.cell 0, .int 1, .int 7] h cs n
  let (h, cs, n, after) ← applyLocalArray .load [a, .int 1] h cs n
  let (h, cs, n, copy) ← applyLocalArray .fromList [snapshot] h cs n
  let (h, cs, n, before) ← applyLocalArray .load [copy, .int 1] h cs n
  let (_, _, _, len) ← applyLocalArray .length [copy] h cs n
  return (after, before, len)

example : arraySnapshotCheck = some (.int 7, .int 3, .int 2) := rfl

/-- Execute a single `Operation::Intrinsic` step. -/
def stepIntrinsic (prog : Program) (s : State) (f : Frame) (rest : List Frame)
    (binding : Local) (kind : IntrinsicKind) (vals : List Val) : StepAction :=
  let sBase := { s with frames := f :: rest }
  match kind with
  | .arena op => stepArena sBase f rest binding op vals
  | .localArray op =>
      match applyLocalArray op vals sBase.heap sBase.cells sBase.nextCell with
      | some (heap, cells, nextCell, result) =>
          .pure .op_intrinsic (storeTop { sBase with heap, cells, nextCell } f rest binding result)
      | none => faultDrop sBase vals .op_intrinsic
  | .refMake =>
      let cid := sBase.nextCell
      let s1 := { sBase with cells := ⟨cid, vals.headD .unit, none⟩ :: sBase.cells, nextCell := cid + 1 }
      .pure .intrinsic_ref_make (storeTop s1 f rest binding (.cell cid))
  | .refGet =>
      match vals with
      | [.cell cid] =>
          match sBase.getCell cid with
          | some slot =>
              let h' := sBase.heap.dupVal dropFuelConst slot.val
              .pure .intrinsic_ref_get (storeTop { sBase with heap := h' } f rest binding slot.val)
          | none => .pure .intrinsic_ref_get (sBase.halt (.fault .typeError))
      | _ => faultDrop sBase vals .intrinsic_ref_get
  | .refSet =>
      match vals with
      | [.cell cid, newVal] =>
          match sBase.getCell cid with
          | some slot =>
              let h' := sBase.heap.dropVal dropFuelConst slot.val
              .pure .intrinsic_ref_set (storeTop { sBase.setCell ⟨cid, newVal, none⟩ with heap := h' } f rest binding .unit)
          | none => faultDrop sBase [newVal] .intrinsic_ref_set
      | _ => faultDrop sBase vals .intrinsic_ref_set
  | .refModify =>
      match vals with
      | [.cell cid, cbVal] =>
          match sBase.getCell cid with
          | some slot =>
              let h' := sBase.heap.dupVal dropFuelConst slot.val
              let (_, sNext) := applyClosureVal prog { sBase with heap := h' } cbVal slot.val (.modifyCell cid binding)
              .pure .intrinsic_ref_modify sNext
          | none => faultDrop sBase [cbVal] .intrinsic_ref_modify
      | _ => faultDrop sBase vals .intrinsic_ref_modify
  | .refSame =>
      match vals with
      | [.cell a, .cell b] => .pure .intrinsic_ref_same (storeTop sBase f rest binding (.bool (a == b)))
      | _ => faultDrop sBase vals .intrinsic_ref_same
  | .scopeRun =>
      match vals with
      | [bodyFn] =>
          let prev := sBase.currentOwner
          let oid := sBase.nextOwner
          let s1 := { sBase with
            owners := OwnerRecord.mkOpen oid :: sBase.owners, nextOwner := oid + 1
            currentOwner := oid, currentEvidence := some oid }
          let (_, s2) := applyClosureVal prog s1 bodyFn (.owner oid) (.closeScope oid prev (some binding))
          .pure .intrinsic_scope_run s2
      | _ => faultDrop sBase vals .intrinsic_scope_run
  | .scopeCurrent =>
      let h' := sBase.heap.dropVals dropFuelConst vals
      .pure .intrinsic_scope_current (storeTop { sBase with heap := h' } f rest binding (.owner sBase.currentOwner))
  | .scopeAddFinalizer | .scopeAddFinalizerExit | .scopeAddClose =>
      let rName := kind.ruleName
      let finFn := vals.headD .unit
      match sBase.getOwner sBase.currentOwner with
      | some o =>
          if o.phase == .closed then
            .pure rName ({ sBase with heap := sBase.heap.dropVal dropFuelConst finFn }.enterUnwind (.die .arenaOwnerClosed))
          else
            let fid := sBase.nextFin
            let o' := { o with finalizers := o.finalizers ++ [⟨fid, finFn⟩] }
            .pure rName (storeTop { sBase.setOwner o' with nextFin := fid + 1 } f rest binding .unit)
      | none =>
          .pure rName ({ sBase with heap := sBase.heap.dropVal dropFuelConst finFn }.enterUnwind (.die .arenaOwnerClosed))
  | .acquireRelease =>
      match vals with
      | [acqTask, relFn] =>
          let h' := sBase.heap.dropVal dropFuelConst relFn
          .pure .intrinsic_acquire_release (awaitTaskVal prog { sBase with heap := h' } acqTask (.bind binding)).2
      | _ => faultDrop sBase vals .intrinsic_acquire_release
  | .bracket =>
      match vals with
      | [acqTask, useFn, relFn] =>
          let h' := sBase.heap.dropVals dropFuelConst [useFn, relFn]
          .pure .intrinsic_bracket (awaitTaskVal prog { sBase with heap := h' } acqTask (.bind binding)).2
      | _ => faultDrop sBase vals .intrinsic_bracket
  | .uninterruptible =>
      .pure .intrinsic_uninterruptible (awaitTaskVal prog sBase (vals.headD .unit) (.bind binding)).2
  | .arenaMake =>
      let s0 := { sBase with heap := sBase.heap.dropVals dropFuelConst vals }
      match s0.getOwner s0.currentOwner with
      | some o =>
          if o.phase == .closed then .pure .intrinsic_arena_make (s0.enterUnwind (.die .arenaOwnerClosed))
          else
            let aid := s0.nextArena
            let o' := { o with arenas := o.arenas ++ [⟨aid, [], false, none⟩] }
            .pure .intrinsic_arena_make (storeTop { s0.setOwner o' with nextArena := aid + 1 } f rest binding (.arena aid))
      | none => .pure .intrinsic_arena_make (s0.enterUnwind (.die .arenaOwnerClosed))
  | .arenaAlloc =>
      match vals with
      | [.arena aid, payload] =>
          match sBase.owners.find? (fun o => o.arenas.any (fun a => a.id == aid)) with
          | some o =>
              match o.arenas.find? (fun a => a.id == aid) with
              | some ar =>
                  if o.phase == .closed || ar.retired then
                    .pure .intrinsic_arena_alloc ({ sBase with heap := sBase.heap.dropVal dropFuelConst payload }.enterUnwind (.die .arenaClosed))
                  else
                    let idx := ar.slots.length
                    let ar' := { ar with slots := ar.slots ++ [payload] }
                    let o' := { o with arenas := ar' :: o.arenas.filter (fun x => x.id != aid) }
                    .pure .intrinsic_arena_alloc (storeTop (sBase.setOwner o') f rest binding (.arenaView aid idx))
              | none => .pure .intrinsic_arena_alloc ({ sBase with heap := sBase.heap.dropVal dropFuelConst payload }.enterUnwind (.die .arenaClosed))
          | none => .pure .intrinsic_arena_alloc ({ sBase with heap := sBase.heap.dropVal dropFuelConst payload }.enterUnwind (.die .arenaClosed))
      | _ => faultDrop sBase vals .intrinsic_arena_alloc
  | .arenaGet =>
      match vals with
      | [.arenaView aid idx] =>
          match sBase.owners.find? (fun o => o.arenas.any (fun a => a.id == aid)) with
          | some o =>
              match o.arenas.find? (fun a => a.id == aid) with
              | some ar =>
                  if o.phase == .closed || ar.retired then .pure .intrinsic_arena_get (sBase.enterUnwind (.die .arenaClosed))
                  else match ar.slots[idx]? with
                    | some v => .pure .intrinsic_arena_get (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst v } f rest binding v)
                    | none => .pure .intrinsic_arena_get (sBase.halt (.fault .typeError))
              | none => .pure .intrinsic_arena_get (sBase.enterUnwind (.die .arenaClosed))
          | none => .pure .intrinsic_arena_get (sBase.enterUnwind (.die .arenaClosed))
      | _ => faultDrop sBase vals .intrinsic_arena_get
  | .raise => .pure .intrinsic_raise (sBase.enterUnwind (.fail (vals.headD .unit)))
  | .try_ =>
      match vals with
      | [bodyFn, handlerFn] =>
          .pure .intrinsic_try (applyClosureVal prog sBase bodyFn .unit (.catch_ handlerFn binding)).2
      | _ => faultDrop sBase vals .intrinsic_try
  | .fromResult =>
      match vals with
      | [.obj cid] =>
          match sBase.heap.get cid with
          | some ⟨_, .tagged 0 _ (v :: _) _⟩ =>
              let h2 := (sBase.heap.dupVal dropFuelConst v).dropVal dropFuelConst (.obj cid)
              .pure .intrinsic_from_result (storeTop { sBase with heap := h2 } f rest binding v)
          | some ⟨_, .tagged _ _ (err :: _) _⟩ =>
              let h2 := (sBase.heap.dupVal dropFuelConst err).dropVal dropFuelConst (.obj cid)
              .pure .intrinsic_from_result ({ sBase with heap := h2 }.enterUnwind (.fail err))
          | _ => faultDrop sBase [.obj cid] .intrinsic_from_result
      | _ => faultDrop sBase vals .intrinsic_from_result
  | .matchFail =>
      .pure .intrinsic_match_fail ({ sBase with heap := sBase.heap.dropVals dropFuelConst vals }.enterUnwind (.die .noMatch))
  | .effectExit =>
      .pure .intrinsic_effect_exit (awaitTaskVal prog sBase (vals.headD .unit) (.captureExit binding)).2
  | .effectDie =>
      .pure .intrinsic_effect_die ({ sBase with heap := sBase.heap.dropVals dropFuelConst vals }.enterUnwind (.die (.custom 1)))
  | .effectCatchDefect =>
      match vals with
      | [handlerFn, taskVal] =>
          .pure .intrinsic_effect_catch_defect (awaitTaskVal prog sBase taskVal (.catchDefect handlerFn binding)).2
      | _ => faultDrop sBase vals .intrinsic_effect_catch_defect
  | .failureRethrow => .pure .intrinsic_failure_rethrow (sBase.enterUnwind (.fail (vals.headD .unit)))
  | .lazyMake | .lazyMakeLocal =>
      let lid := sBase.nextLazy
      let s1 := { sBase with lazies := ⟨lid, .pending (vals.headD .unit)⟩ :: sBase.lazies, nextLazy := lid + 1 }
      .pure .intrinsic_lazy_make (storeTop s1 f rest binding (.lazy lid))
  | .lazyForce =>
      match vals with
      | [.lazy lid] =>
          match sBase.getLazy lid with
          | some ⟨_, .doneOk v⟩ =>
              .pure .intrinsic_lazy_force (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst v } f rest binding v)
          | some ⟨_, .doneFail c⟩ => .pure .intrinsic_lazy_force (sBase.enterUnwind c)
          | some ⟨_, .running⟩ => .pure .intrinsic_lazy_force (sBase.enterUnwind (.die .lazyCycle))
          | some ⟨_, .pending taskVal⟩ =>
              .pure .intrinsic_lazy_force (awaitTaskVal prog (sBase.setLazy ⟨lid, .running⟩) taskVal (.lazyComplete lid binding)).2
          | none => .pure .intrinsic_lazy_force (sBase.halt (.fault .typeError))
      | _ => faultDrop sBase vals .intrinsic_lazy_force
  | .layerSucceed =>
      match vals with
      | [.obj tid, implVal] =>
          let key := match sBase.heap.get tid with | some ⟨_, .serviceTag k⟩ => k | _ => tid
          let (h2, layerVal) := (sBase.heap.dropVal dropFuelConst (.obj tid)).alloc (.layer [(key, implVal)])
          .pure .intrinsic_layer_succeed (storeTop { sBase with heap := h2 } f rest binding layerVal)
      | _ => faultDrop sBase vals .intrinsic_layer_succeed
  | .layerRun =>
      match vals with
      | [layerVal, bodyFn] =>
          let prev := sBase.currentOwner
          let oid := sBase.nextOwner
          let s1 := { sBase with
            heap := sBase.heap.dropVal dropFuelConst layerVal
            owners := OwnerRecord.mkOpen oid :: sBase.owners
            nextOwner := oid + 1, currentOwner := oid }
          .pure .intrinsic_layer_run (applyClosureVal prog s1 bodyFn .unit (.layerRun oid prev binding)).2
      | _ => faultDrop sBase vals .intrinsic_layer_run
  | .layerMerge =>
      let (h2, merged) := (sBase.heap.dropVals dropFuelConst vals).alloc (.layer [])
      .pure .intrinsic_layer_merge (storeTop { sBase with heap := h2 } f rest binding merged)
  | .fiberSpawn =>
      let taskVal := vals.headD .unit
      let fid := sBase.nextFiber
      let childFrames := match taskVal with
        | .obj cid =>
            match sBase.heap.get cid with
            | some ⟨_, .task code _⟩ =>
                match prog.getFunction code with
                | some fn =>
                    -- A task body takes itself and `()`, like every other task entry.
                    if fn.params.length == 2 then
                      [prog.enterFrame code fn (fn.params.zip [taskVal, .unit]) .top
                        sBase.currentEvidence]
                    else []
                | none => []
            | _ => []
        | _ => []
      let child : FiberState :=
        { id := fid, status := .runnable, frames := childFrames
          owner := sBase.currentOwner, evidence := sBase.currentEvidence
          interruptPending := false, maskDepth := 0 }
      let s1 := { sBase with fibers := child :: sBase.fibers, runQueue := sBase.runQueue ++ [fid], nextFiber := fid + 1 }
      .pure .fiber_spawn (storeTop s1 f rest binding (.fiber fid))
  | .fiberJoin =>
      match vals with
      | [.fiber fid] =>
          match sBase.fibers.find? (fun fb => fb.id == fid) with
          | some fb =>
              match fb.status with
              | .completed v => .pure .fiber_join (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst v } f rest binding v)
              | .failed c => .pure .fiber_join (sBase.enterUnwind c)
              | _ => .pure .fiber_join { sBase with mode := .scheduling }
          | none => .pure .fiber_join (sBase.halt (.fault .typeError))
      | _ => faultDrop sBase vals .fiber_join
  | .fiberYield =>
      let s1 := storeTop { sBase with heap := sBase.heap.dropVals dropFuelConst vals } f rest binding .unit
      .pure .fiber_yield { s1 with mode := .scheduling, runQueue := s1.runQueue ++ [s1.activeFiber] }
  | .fiberInterrupt =>
      match vals with
      | [.fiber fid] =>
          let fibers' := sBase.fibers.map fun fb => if fb.id == fid then { fb with interruptPending := true } else fb
          .pure .fiber_interrupt (storeTop { sBase with fibers := fibers' } f rest binding .unit)
      | _ => faultDrop sBase vals .fiber_interrupt
  | .asyncOther _ =>
      .pure .op_intrinsic (storeTop { sBase with heap := sBase.heap.dropVals dropFuelConst vals } f rest binding .unit)
  | .hostPrint => .host .host_call ⟨0, false, vals⟩ (applyHostResp sBase f rest binding)
  | .hostPrimitive tag => .host .host_call ⟨tag, false, vals⟩ (applyHostResp sBase f rest binding)
  | .hostService tag => .host .host_call ⟨1000 + tag, false, vals⟩ (applyHostResp sBase f rest binding)
  | .cli tag => .host .host_call ⟨2000 + tag, false, vals⟩ (applyHostResp sBase f rest binding)
  | .pure _ =>
      .pure .intrinsic_pure (storeTop { sBase with heap := sBase.heap.dropVals dropFuelConst vals } f rest binding .unit)

end Flick.MemoryMachine
