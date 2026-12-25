import Formal.MemoryMachine.State

/-!
# Unwinding, Discarding, and C0–C6 Owner Closing Semantics (#979)

Defines the small-step transitions for:
- C0–C6 owner closing (`stepClosing`):
  1. `scope_close_hooks`: drain C0–C1 owner hooks before waiting on children;
  2. `scope_close_children`: C2–C4 interrupt/wait for all child fibers, then
     snapshot registered finalizers in reverse registration order (LIFO) and
     transition to `.finalizing`;
  3. `scope_close_finalizer`: C5 run each finalizer in strict LIFO order while
     all arenas remain live (`retired = false`), appending to `finalizerLog`;
  4. `scope_retire_arenas`: C6 detach and retire all arenas once finalizers are
     empty, transition to `.closed`, and resume normal return / unwind / discard;
  5. `scope_close_idempotent`: closing an already-closed owner runs zero
     finalizers and immediately resumes;
- Exception unwinding (`stepUnwinding`);
- Frame discarding (`stepDiscarding`) for `abort`, `control` discontinuation,
  `loopExit`, and `unwrapOption` `None`.
-/

namespace Flick.MemoryMachine

def dropFuelConst : Nat := 64

/-- Release frame-owned locals, vars, and iterators upon popping a frame. -/
def releaseFrameResources (s : State) (f : Frame) : State :=
  let h1 := s.heap.dropVals dropFuelConst (f.locals.map Prod.snd)
  let varVals := f.vars.filterMap fun vid => (s.getVar vid).map VarSlot.val
  let h2 := h1.dropVals dropFuelConst varVals
  let iterVals := f.iters.flatMap fun iid =>
    match s.getIter iid with
    | some it => it.remaining
    | none => []
  let h3 := h2.dropVals dropFuelConst iterVals
  { s with
    heap := h3
    vars := s.vars.filter (fun v => !f.vars.contains v.id)
    iters := s.iters.filter (fun i => !f.iters.contains i.id) }

/-- Deliver a value to the top caller frame or halt at `Dest.top`. -/
def deliverToFrame (s : State) (binding : Option Local) (val : Val) : State :=
  match binding, s.frames with
  | some b, top :: rest =>
      { s with mode := .running, frames := top.setLocal b val :: rest }
  | none, [] =>
      { s with mode := .halted (.returned val) }
  | none, _ :: _ =>
      { s with mode := .running }
  | some _, [] =>
      { s with mode := .halted (.returned val) }

/-- Resume execution after C0–C6 close completes. -/
def finishCloseResume (s : State) : CloseResume → State
  | .deliverVal prevOwner binding val =>
      deliverToFrame { s with currentOwner := prevOwner } binding val
  | .continueUnwind prevOwner cause =>
      { s with currentOwner := prevOwner, mode := .unwinding cause }
  | .continueDiscard prevOwner frames exit resume =>
      { s with currentOwner := prevOwner, mode := .discarding frames exit resume }

/-- Push a new call frame for `code` with `args`; returns `none` only when
`code` is missing or arity mismatches (impossible for validated programs). -/
def pushCallFrame (prog : Program) (s : State) (code : CodeId) (args : List Val)
    (dest : Dest) : Option State :=
  match prog.getFunction code with
  | none => none
  | some fn =>
      if fn.params.length != args.length then none
      else
        let frame := prog.enterFrame code fn (fn.params.zip args) dest s.currentEvidence
        some { s with mode := .running, frames := frame :: s.frames }

/-- The values an arena holds: its slots and its buffers' elements. -/
def ArenaRecord.held (a : ArenaRecord) : List Val :=
  a.slots ++ (a.block.map fun b => b.buffers.flatMap ArenaBuffer.elements).getD []

/-- Retire every arena owned by `o`, dropping all held values, releasing
every block and marking every arena `retired := true`. A block a host
operation works with stays until that ends (`ArenaRecord.complete`): nothing
reaches it through a retired arena. -/
def retireOwnerArenas (h : Heap) (o : OwnerRecord) : Heap × OwnerRecord :=
  let allSlots := o.arenas.flatMap ArenaRecord.held
  let h' := h.dropVals dropFuelConst allSlots
  let retiredArenas := o.arenas.map fun a =>
    { a with slots := [], retired := true, block := a.block.filter ArenaBlock.inFlight }
  (h', { o with phase := .closed, hooks := [], children := [], finalizers := [],
                arenas := retiredArenas })

/-- Returns every buffer pool slot leased to `holder`, in every block, as
the close of `holder` does before its own arenas retire. -/
def State.reclaimLeases (s : State) (holder : OwnerId) : State :=
  { s with owners := s.owners.map fun o =>
      { o with arenas := o.arenas.map fun a =>
          { a with block := a.block.map fun b => (b.clearHeld holder (.int 0)).reclaimHolder holder } } }

/-- Single operational step of C0–C6 owner closing. -/
def stepClosing (s : State) (oid : OwnerId) (exit : ExitPath)
    (pendingFins : List FinalizerEntry) (resume : CloseResume) : RuleName × State :=
  match s.getOwner oid with
  | none =>
      (.scope_close_idempotent, finishCloseResume s resume)
  | some o =>
      match o.phase with
      | .closed =>
          (.scope_close_idempotent, finishCloseResume s resume)
      | .open_ =>
          let o' := { o with phase := .closingHooks }
          (.scope_close_hooks, { s.setOwner o' with mode := .closing oid exit pendingFins resume })
      | .closingHooks =>
          match o.hooks with
          | _ :: restHooks =>
              let o' := { o with hooks := restHooks }
              (.scope_close_hooks,
                { s.setOwner o' with mode := .closing oid exit pendingFins resume })
          | [] =>
              let o' := { o with phase := .closingChildren }
              (.scope_close_children,
                { s.setOwner o' with mode := .closing oid exit pendingFins resume })
      | .closingChildren =>
          match o.children with
          | _ :: restChildren =>
              let o' := { o with children := restChildren }
              (.scope_close_children,
                { s.setOwner o' with mode := .closing oid exit pendingFins resume })
          | [] =>
              let lifoFins := o.finalizers.reverse
              let o' := { o with phase := .finalizing, finalizers := [] }
              (.scope_close_children,
                { s.setOwner o' with mode := .closing oid exit lifoFins resume })
      | .finalizing =>
          match pendingFins with
          | fin :: restFins =>
              let ev : FinalizerEvent :=
                { owner := oid
                  finId := fin.id
                  exit := exit
                  arenasLiveAtRun := o.allArenasLive
                  childrenEmptyAtRun := o.children.isEmpty }
              let h' := s.heap.dropVal dropFuelConst fin.fnVal
              let s' :=
                { s with
                  heap := h'
                  finalizerLog := s.finalizerLog ++ [ev]
                  mode := .closing oid exit restFins resume }
              (.scope_close_finalizer, s')
          | [] =>
              let (h', oClosed) := retireOwnerArenas s.heap o
              let s' := finishCloseResume { (s.reclaimLeases oid).setOwner oClosed with heap := h' }
                resume
              (.scope_retire_arenas, s')

/-- Begin C0–C6 closing of `oid` under `exit` with continuation `resume`. -/
def beginCloseOwner (s : State) (oid : OwnerId) (exit : ExitPath)
    (resume : CloseResume) : State :=
  { s with mode := .closing oid exit [] resume }

/-- Unwind `cause` into `dest`, the destination of the frame just popped;
`s1` is the state after releasing that frame. -/
def unwindInto (prog : Program) (s1 : State) (cause : Cause) : Dest → RuleName × State
  | .catch_ handler binding =>
      match cause with
      | .fail payload =>
          match handler with
          | .obj cid =>
              match s1.heap.get cid with
              | some ⟨_, .closure code _⟩ =>
                  match prog.getFunction code with
                  | some fn =>
                      -- The handler takes itself and the payload.
                      if fn.params.length == 2 then
                        let fNew := prog.enterFrame code fn (fn.params.zip [handler, payload])
                          (.bind binding) s1.currentEvidence
                        (.unwind_catch, { s1 with mode := .running, frames := fNew :: s1.frames })
                      else (.unwind_frame, s1.enterUnwind cause)
                  | none => (.unwind_frame, s1.enterUnwind cause)
              | _ => (.unwind_frame, s1.enterUnwind cause)
          | _ =>
              let s2 := deliverToFrame s1 (some binding) payload
              (.unwind_catch, s2)
      | _ =>
          let h' := s1.heap.dropVal dropFuelConst handler
          (.unwind_frame, { s1 with heap := h', mode := .unwinding cause })
  | .catchDefect handler binding =>
      match cause with
      | .die _ =>
          let h' := s1.heap.dropVal dropFuelConst handler
          let s2 := deliverToFrame { s1 with heap := h' } (some binding) .unit
          (.unwind_catch_defect, s2)
      | _ =>
          let h' := s1.heap.dropVal dropFuelConst handler
          (.unwind_frame, { s1 with heap := h', mode := .unwinding cause })
  | .captureExit binding =>
      let (h', exitObj) := s1.heap.alloc (.exitVal false .unit)
      let s2 := deliverToFrame { s1 with heap := h' } (some binding) exitObj
      (.unwind_capture_exit, s2)
  | .handle actId binding =>
      match s1.getAct actId with
      | some act =>
          let s2 := { s1.removeAct actId with currentOwner := act.owner }
          match act.errFn, cause with
          | some errFn, .fail payload =>
              let h' := s2.heap.dropVal dropFuelConst errFn
              let s3 := deliverToFrame { s2 with heap := h' } (some binding) payload
              (.unwind_handler_error, s3)
          | _, _ =>
              (.unwind_frame, s2.enterUnwind cause)
      | none =>
          (.unwind_frame, s1.enterUnwind cause)
  | .discontinue contId _ =>
      match s1.getCont contId with
      | some (.live capFrames _ _) =>
          let s2 := s1.setCont contId .discontinued
          (.unwind_discontinue,
            { s2 with mode := .discarding capFrames .abortDiscontinue (.resumeUnwind cause) })
      | _ =>
          (.unwind_frame, s1.enterUnwind cause)
  | .closeScope oid prev _ =>
      let exitPath := match cause with
        | .interrupt _ => .cancellation
        | _ => .raiseUnwind
      (.unwind_scope, beginCloseOwner s1 oid exitPath (.continueUnwind prev cause))
  | .layerRun oid prev _ =>
      let exitPath := match cause with
        | .interrupt _ => .cancellation
        | _ => .raiseUnwind
      (.unwind_scope, beginCloseOwner s1 oid exitPath (.continueUnwind prev cause))
  | .restoreOwner prev _ =>
      (.unwind_frame, { s1 with currentOwner := prev, mode := .unwinding cause })
  | .restoreEvidence prevEv _ =>
      (.unwind_frame, { s1 with currentEvidence := prevEv, mode := .unwinding cause })
  | .initGlobal name _ =>
      (.unwind_frame, { s1.setGlobal name none with mode := .unwinding cause })
  | .lazyComplete lid _ =>
      (.unwind_frame, { s1.setLazy ⟨lid, .doneFail cause⟩ with mode := .unwinding cause })
  | .loop_ _ _ savedArgs _ =>
      let h' := s1.heap.dropVals dropFuelConst savedArgs
      (.unwind_frame, { s1 with heap := h', mode := .unwinding cause })
  | .genStrict items _ =>
      let h' := s1.heap.dropVals dropFuelConst items
      (.unwind_frame, { s1 with heap := h', mode := .unwinding cause })
  | .top | .bind _ | .bindMulti _ | .fnBoundary _ | .modifyCell _ _ =>
      (.unwind_frame, s1.enterUnwind cause)

/-- Single operational step of exception/defect/interrupt unwinding. -/
def stepUnwinding (prog : Program) (s : State) (cause : Cause) : RuleName × State :=
  match s.frames with
  | [] =>
      (.unwind_halt, s.halt (.raised cause))
  | frame :: rest =>
      let s0 := releaseFrameResources { s with frames := rest } frame
      unwindInto prog { s0 with currentEvidence := rest.head?.bind Frame.evidence } cause frame.dest

/-- Finish a discard whose frames are all gone. -/
def discardDone (prog : Program) (s : State) : DiscardResume → RuleName × State
  | .deliverVal binding val =>
      (.discard_done, deliverToFrame s (some binding) val)
  | .returnNone binding =>
      let (h', noneVal) := s.heap.alloc (.tagged 0 0 [] none)
      (.discard_done, deliverToFrame { s with heap := h' } (some binding) noneVal)
  | .resumeUnwind cause =>
      (.discard_done, s.enterUnwind cause)
  | .invokeAbort fnVal args binding =>
      let h' := s.heap.dropVals dropFuelConst (fnVal :: args)
      (.discard_done, deliverToFrame { s with heap := h' } (some binding) .unit)
  | .invokeControl fnVal args contId binding =>
      let h' := s.heap.dropVals dropFuelConst (fnVal :: args)
      let s1 := { s with heap := h' }
      match s1.getCont contId with
      | some (.live capFrames _ _) =>
          let s2 := s1.setCont contId .discontinued
          (.control_discontinue,
            { s2 with mode := .discarding capFrames .abortDiscontinue (.deliverVal binding .unit) })
      | _ =>
          (.discard_done, deliverToFrame s1 (some binding) .unit)
  | .loopContinue id code args binding =>
      -- The next iteration's frame and its loop destination each own the arguments.
      let h' := args.foldl (fun acc v => acc.dupVal dropFuelConst v) s.heap
      match pushCallFrame prog { s with heap := h' } code args
          (.loop_ id code args binding) with
      | some sNext => (.discard_done, sNext)
      | none => (.discard_done, { s with heap := h' }.halt (.fault .invalidCode))

/-- `s` without handler activation `actId`, back under the activation's owner. -/
def State.leaveAct (s : State) (actId : ActId) : State :=
  match s.getAct actId with
  | some act => { s.removeAct actId with currentOwner := act.owner }
  | none => s

/-- Discard a frame with destination `dest`; `s0` is the state after releasing
it and `rest` the frames still to discard. -/
def discardFrame (s0 : State) (rest : List Frame) (exit : ExitPath) (resume : DiscardResume) :
    Dest → RuleName × State
  | .closeScope oid prev _ =>
      (.discard_scope,
        beginCloseOwner s0 oid exit (.continueDiscard prev rest exit resume))
  | .layerRun oid prev _ =>
      (.discard_scope,
        beginCloseOwner s0 oid exit (.continueDiscard prev rest exit resume))
  | .handle actId _ =>
      (.discard_frame, { s0.leaveAct actId with mode := .discarding rest exit resume })
  | .loop_ _ _ savedArgs _ =>
      let h' := s0.heap.dropVals dropFuelConst savedArgs
      (.discard_frame, { s0 with heap := h', mode := .discarding rest exit resume })
  | .discontinue contId _ =>
      let extra := match s0.getCont contId with
        | some (.live capFrames _ _) => capFrames
        | _ => []
      let s1 := s0.setCont contId .discontinued
      (.discard_frame, { s1 with mode := .discarding (extra ++ rest) exit resume })
  | _ =>
      (.discard_frame, { s0 with mode := .discarding rest exit resume })

/-- Single operational step of abort/discontinue/loopExit/unwrapOption discarding. -/
def stepDiscarding (prog : Program) (s : State) (frames : List Frame) (exit : ExitPath)
    (resume : DiscardResume) : RuleName × State :=
  match frames with
  | [] => discardDone prog s resume
  | frame :: rest => discardFrame (releaseFrameResources s frame) rest exit resume frame.dest

end Flick.MemoryMachine
