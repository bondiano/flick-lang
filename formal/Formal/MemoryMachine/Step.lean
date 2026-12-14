import Formal.MemoryMachine.StepOps

/-!
# Master Step Function and Operational Step Relation (#979)

Defines:
- `stepReturn`: normal return delivery across every `Dest` (including `handle`
  return arm, `discontinue` discarding unresumed captured frames, `closeScope`
  entering C0–C6 close, `loop_`, `catch_`, `modifyCell`, etc.);
- `stepRunning`: dispatches `Dup`, `Drop`, `Let`, `Return`, and `Branch`;
- `stepScheduling`: FIFO cooperative fiber scheduler;
- `stepPure`: master deterministic single-step dispatcher;
- `Step (prog : Program) (oracle : HostOracle) : State → RuleName → State → Prop`:
  small-step operational semantics relation parameterized by an explicit host oracle;
- `MultiStep (prog : Program) (oracle : HostOracle)`: reflexive-transitive step trace.
-/

namespace Flick.MemoryMachine

/-- Deliver a returned value `val` from a popped frame according to `dest`. -/
def stepReturn (prog : Program) (s : State) (dest : Dest) (val : Val) : RuleName × State :=
  match dest with
  | .top => (.exit_return, s.halt (.returned val))
  | .bind b => (.exit_return, deliverToFrame s (some b) val)
  | .bindMulti _ =>
      let h' := s.heap.dropVal dropFuelConst val
      (.exit_return, { s with heap := h' }.halt (.fault .typeError))
  | .initGlobal name b =>
      let s1 := s.setGlobal name (some val)
      let h' := s1.heap.dupVal dropFuelConst val
      (.exit_return, deliverToFrame { s1 with heap := h' } b val)
  | .handle actId b =>
      match s.getAct actId with
      | some act =>
          let s1 := { s.removeAct actId with currentOwner := act.owner }
          match act.retFn with
          | some retFn =>
              let (_, s2) := applyClosureVal prog s1 retFn val (.bind b)
              (.exit_return, s2)
          | none => (.exit_return, deliverToFrame s1 (some b) val)
      | none => (.exit_return, deliverToFrame s (some b) val)
  | .discontinue contId b =>
      match s.getCont contId with
      | some (.live capFrames _ _) =>
          let s1 := s.setCont contId .discontinued
          (.control_discontinue,
            { s1 with mode := .discarding capFrames .abortDiscontinue (.deliverVal b val) })
      | _ => (.exit_return, deliverToFrame s (some b) val)
  | .catch_ handler b | .catchDefect handler b =>
      let h' := s.heap.dropVal dropFuelConst handler
      (.exit_return, deliverToFrame { s with heap := h' } (some b) val)
  | .captureExit b =>
      let (h', exitObj) := s.heap.alloc (.exitVal true val)
      (.exit_return, deliverToFrame { s with heap := h' } (some b) exitObj)
  | .closeScope oid prev b =>
      (.exit_return, beginCloseOwner s oid .normalReturn (.deliverVal prev b val))
  | .layerRun oid prev b =>
      (.exit_return, beginCloseOwner s oid .normalReturn (.deliverVal prev (some b) val))
  | .restoreOwner prev b =>
      (.exit_return, deliverToFrame { s with currentOwner := prev } (some b) val)
  | .restoreEvidence prevEv b =>
      (.exit_return, deliverToFrame { s with currentEvidence := prevEv } (some b) val)
  | .loop_ id code savedArgs b =>
      let h1 := s.heap.dropVal dropFuelConst val
      let h2 := savedArgs.foldl (fun acc v => acc.dupVal dropFuelConst v) h1
      match pushCallFrame prog { s with heap := h2 } code savedArgs (.loop_ id code savedArgs b) with
      | some sNext => (.exit_return, sNext)
      | none => (.exit_return, { s with heap := h2 }.halt (.fault .invalidCode))
  | .fnBoundary b => (.exit_return, deliverToFrame s (some b) val)
  | .genStrict items b =>
      let h1 := s.heap.dropVal dropFuelConst val
      let (h2, listVal) := h1.alloc (.tagged 0 items.length items none)
      (.exit_return, deliverToFrame { s with heap := h2 } (some b) listVal)
  | .modifyCell cid b =>
      match val with
      | .obj id =>
          match s.heap.get id with
          | some ⟨_, .tagged _ 2 [resVal, newVal] _⟩ =>
              let h1 := (s.heap.dupVal dropFuelConst resVal).dupVal dropFuelConst newVal
              let h2 := h1.dropVal dropFuelConst (.obj id)
              let h3 := match s.getCell cid with
                | some old => h2.dropVal dropFuelConst old.val
                | none => h2
              let s1 := { s.setCell ⟨cid, newVal, none⟩ with heap := h3 }
              (.exit_return, deliverToFrame s1 (some b) resVal)
          | _ =>
              let h' := s.heap.dropVal dropFuelConst (.obj id)
              (.exit_return, { s with heap := h' }.halt (.fault .typeError))
      | _ =>
          let h' := s.heap.dropVal dropFuelConst val
          (.exit_return, { s with heap := h' }.halt (.fault .typeError))
  | .lazyComplete lid b =>
      let h' := s.heap.dupVal dropFuelConst val
      let s1 := { s.setLazy ⟨lid, .doneOk val⟩ with heap := h' }
      (.exit_return, deliverToFrame s1 (some b) val)

/-- Single step while `s.mode = .running`. -/
def stepRunning (prog : Program) (s : State) : StepAction :=
  match s.frames with
  | [] =>
      if s.runQueue.isEmpty then .pure .halt_ok (s.halt (.returned .unit))
      else .pure .fiber_complete { s with mode := .scheduling }
  | frame :: rest =>
      match frame.block.instrs[frame.atIdx]? with
      | some instr =>
          let fAdv := { frame with atIdx := frame.atIdx + 1 }
          match instr with
          | .dup localId =>
              match fAdv.getLocal localId with
              | none => .pure .instr_dup (s.halt (.fault .invalidLocal))
              | some v =>
                  if isReuseTokenVal s.heap v then
                    .pure .instr_dup (s.halt (.fault .reuseTokenEscape))
                  else
                    let h' := s.heap.dupVal dropFuelConst v
                    .pure .instr_dup (storeTop { s with heap := h' } fAdv rest localId v)
          | .drop localId =>
              match fAdv.takeLocal localId with
              | none => .pure .instr_drop (s.halt (.fault .invalidLocal))
              | some (v, f1) =>
                  let h' := s.heap.dropVal dropFuelConst v
                  .pure .instr_drop { s with heap := h', frames := f1 :: rest }
          | .let_ binding op =>
              stepOp prog s fAdv rest binding op
      | none =>
          match frame.block.exit with
          | .ret localId =>
              match frame.takeLocal localId with
              | none => .pure .exit_return (s.halt (.fault .invalidLocal))
              | some (v, f1) =>
                  if isReuseTokenVal s.heap v then
                    .pure .exit_return (s.halt (.fault .reuseTokenEscape))
                  else if !f1.locals.isEmpty then
                    .pure .exit_return (s.halt (.fault .leftoverLocals))
                  else
                    let s0 := releaseFrameResources { s with frames := rest } f1
                    let s1 := { s0 with currentEvidence := rest.head?.bind Frame.evidence }
                    let (r, s2) := stepReturn prog s1 f1.dest v
                    .pure r s2
          | .branch cond thenBlk elseBlk =>
              match frame.takeLocal cond with
              | some (.bool true, f1) =>
                  let fNext := { f1 with block := thenBlk, atIdx := 0 }
                  .pure .exit_branch_true { s with frames := fNext :: rest }
              | some (.bool false, f1) =>
                  let fNext := { f1 with block := elseBlk, atIdx := 0 }
                  .pure .exit_branch_false { s with frames := fNext :: rest }
              | some (v, _) =>
                  let h' := s.heap.dropVal dropFuelConst v
                  .pure .exit_branch_false ({ s with heap := h' }.halt (.fault .typeError))
              | none => .pure .exit_branch_false (s.halt (.fault .invalidLocal))

/-- FIFO cooperative fiber scheduler transition. -/
def stepScheduling (s : State) : RuleName × State :=
  match s.runQueue with
  | [] => (.fiber_deadlock, s.halt (.fault .deadlock))
  | nextFid :: restQ =>
      match s.fibers.find? (fun fb => fb.id == nextFid) with
      | some fb =>
          let s1 :=
            { s with
              activeFiber := nextFid
              runQueue := restQ
              frames := fb.frames
              currentOwner := fb.owner
              currentEvidence := fb.evidence
              mode := if fb.interruptPending && fb.maskDepth == 0
                      then .unwinding (.interrupt s.activeFiber)
                      else .running }
          (.fiber_switch, s1)
      | none =>
          (.fiber_switch, { s with runQueue := restQ, mode := .scheduling })

/-- One deterministic step of a machine whose running frames step with
`running`. Unwinding, closing, discarding and scheduling are shared by the
memory IR machine and the bytecode machine. -/
def stepWith (prog : Program) (running : State → StepAction) (s : State) : StepAction :=
  match s.mode with
  | .halted _ => .stuck
  | _ =>
      match s.fuel with
      | 0 => .pure .fault_out_of_fuel (s.halt (.fault .outOfFuel))
      | f + 1 =>
          let sTick := { s with fuel := f }
          match sTick.mode with
          | .halted _ => .stuck
          | .running => running sTick
          | .unwinding cause =>
              let (r, s') := stepUnwinding prog sTick cause
              .pure r s'
          | .closing oid exit pending resume =>
              let (r, s') := stepClosing sTick oid exit pending resume
              .pure r s'
          | .discarding frames exit resume =>
              let (r, s') := stepDiscarding prog sTick frames exit resume
              .pure r s'
          | .scheduling =>
              let (r, s') := stepScheduling sTick
              .pure r s'

/-- Master deterministic single-step dispatcher (prior to host oracle resolution). -/
def stepPure (prog : Program) (s : State) : StepAction :=
  stepWith prog (stepRunning prog) s

/-- Mechanized small-step operational semantics of the full memory IR machine,
parameterized by an explicit relational host oracle `oracle`. -/
inductive Step (prog : Program) (oracle : HostOracle) : State → RuleName → State → Prop where
  | pure {s s' : State} {r : RuleName} :
      ¬ s.isTerminal →
      stepPure prog s = .pure r s' →
      Step prog oracle s r s'
  | host {s : State} {r : RuleName} {req : HostReq} {k : HostResp → HostWorld → State}
      {resp : HostResp} {w' : HostWorld} :
      ¬ s.isTerminal →
      stepPure prog s = .host r req k →
      oracle s.world req resp w' →
      Step prog oracle s r (k resp w')

/-- Reflexive-transitive closure of `Step` collecting exact executed `RuleName`s. -/
inductive MultiStep (prog : Program) (oracle : HostOracle) :
    State → List RuleName → State → Prop where
  | refl (s : State) : MultiStep prog oracle s [] s
  | cons {s₁ s₂ s₃ : State} {r : RuleName} {rs : List RuleName} :
      Step prog oracle s₁ r s₂ →
      MultiStep prog oracle s₂ rs s₃ →
      MultiStep prog oracle s₁ (r :: rs) s₃

theorem MultiStep.trans {prog : Program} {oracle : HostOracle}
    {s₁ s₂ s₃ : State} {rs₁ rs₂ : List RuleName}
    (h₁ : MultiStep prog oracle s₁ rs₁ s₂)
    (h₂ : MultiStep prog oracle s₂ rs₂ s₃) :
    MultiStep prog oracle s₁ (rs₁ ++ rs₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

end Flick.MemoryMachine
