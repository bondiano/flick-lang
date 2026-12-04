import Formal.MemoryMachine.Unwind

/-!
# Shared Step Helpers (#979)

Core helpers shared across intrinsic, data, and control-flow stepping:
`StepAction`, operand staging, frame pushing, unary closure application
(including one-shot continuation resume & `ResumeTwice` defect), task await,
handler-frame lookup, and host oracle response application.
-/

namespace Flick.MemoryMachine

/-- Result of one deterministic single-step dispatch before resolving a host oracle call. -/
inductive StepAction where
  | pure (rule : RuleName) (next : State)
  | host (rule : RuleName) (req : HostReq) (cont : HostResp → HostWorld → State)
  | stuck

/-- Take a list of consumed locals from the top frame in order. -/
def takeLocals (f : Frame) : List Local → Option (List Val × Frame)
  | [] => some ([], f)
  | l :: rest =>
      match f.takeLocal l with
      | none => none
      | some (v, f1) =>
          match takeLocals f1 rest with
          | none => none
          | some (vs, f2) => some (v :: vs, f2)

/-- Replace top frame with `f` (storing `binding := val`). -/
def storeTop (s : State) (f : Frame) (rest : List Frame) (binding : Local) (val : Val) : State :=
  { s with frames := f.setLocal binding val :: rest }

/-- Point the handler frame at the bottom of a resumed continuation at the
resumer's binding, so the handled computation's result reaches the resumer. -/
def retargetHandle (binding : Local) : List Frame → List Frame
  | [] => []
  | [f] =>
      match f.dest with
      | .handle actId _ => [{ f with dest := .handle actId binding }]
      | _ => [f]
  | f :: fs => f :: retargetHandle binding fs

/-- Split `frames` at the nearest frame whose destination `sel` selects:
the frames above it, that frame, the selected payload, and the frames below. -/
def splitAtDest {α : Type} (sel : Dest → Option α) :
    List Frame → Option (List Frame × Frame × α × List Frame)
  | [] => none
  | f :: fs =>
      match sel f.dest with
      | some a => some ([], f, a, fs)
      | none => (splitAtDest sel fs).map fun (above, t, a, below) => (f :: above, t, a, below)

/-- Selects the frame of loop `id`: its body, saved arguments and binding. -/
def loopDest (id : Nat) : Dest → Option (CodeId × List Val × Local)
  | .loop_ lid code args b => if lid == id then some (code, args, b) else none
  | _ => none

/-- Selects a function-boundary frame: its binding. -/
def boundaryDest : Dest → Option Local
  | .fnBoundary b => some b
  | _ => none

/-- Invoke a unary closure or one-shot continuation `fnVal` on `argVal`. -/
def applyClosureVal (prog : Program) (s : State) (fnVal argVal : Val)
    (dest : Dest) : RuleName × State :=
  match fnVal with
  | .cont cid =>
      match s.getCont cid with
      | some (.live capFrames capOwner capBind) =>
          match dest with
          | .bind b =>
              let s1 := s.setCont cid .consumed
              let restored := match capFrames with
                | top :: rest => top.setLocal capBind argVal :: rest
                | [] => []
              (.control_resume,
                { s1 with
                  mode := .running
                  currentOwner := capOwner
                  frames := retargetHandle b restored ++ s1.frames })
          | _ =>
              -- Both VM tiers resume a continuation only from a call.
              let h' := s.heap.dropVal dropFuelConst argVal
              (.op_apply, { s with heap := h' }.halt (.fault .typeError))
      | some .consumed | some .discontinued =>
          let h' := s.heap.dropVal dropFuelConst argVal
          (.control_resume_twice, { s with heap := h' }.enterUnwind (.die .resumeTwice))
      | none =>
          let h' := s.heap.dropVal dropFuelConst argVal
          (.op_apply, { s with heap := h' }.halt (.fault .typeError))
  | .obj cid =>
      match s.heap.get cid with
      | some ⟨_, .closure code _⟩ =>
          match pushCallFrame prog s code [fnVal, argVal] dest with
          | some s' => (.op_apply, s')
          | none =>
              let h' := s.heap.dropVals dropFuelConst [fnVal, argVal]
              (.op_apply, { s with heap := h' }.halt (.fault .invalidCode))
      | _ =>
          let h' := s.heap.dropVals dropFuelConst [fnVal, argVal]
          (.op_apply, { s with heap := h' }.halt (.fault .typeError))
  | _ =>
      let h' := s.heap.dropVals dropFuelConst [fnVal, argVal]
      (.op_apply, { s with heap := h' }.halt (.fault .typeError))

/-- Await a delayed `Task` value `taskVal` with destination `dest`. -/
def awaitTaskVal (prog : Program) (s : State) (taskVal : Val) (dest : Dest) : RuleName × State :=
  match taskVal with
  | .obj cid =>
      match s.heap.get cid with
      | some ⟨_, .task code _⟩ =>
          match pushCallFrame prog s code [taskVal, .unit] dest with
          | some s' => (.op_await, s')
          | none =>
              let h' := s.heap.dropVal dropFuelConst taskVal
              (.op_await, { s with heap := h' }.halt (.fault .invalidCode))
      | _ =>
          let h' := s.heap.dropVal dropFuelConst taskVal
          (.op_await, { s with heap := h' }.halt (.fault .typeError))
  | _ =>
      let h' := s.heap.dropVal dropFuelConst taskVal
      (.op_await, { s with heap := h' }.halt (.fault .typeError))

/-- Apply a host oracle response to bind `binding`, raise `Cause`, or halt on fault. -/
def applyHostResp (s : State) (f : Frame) (rest : List Frame) (binding : Local)
    (resp : HostResp) (w' : HostWorld) : State :=
  let sW := { s with world := w', frames := f :: rest }
  match resp with
  | .ok v => storeTop sW f rest binding v
  | .fail c => sW.enterUnwind c
  | .fault flt => sW.halt (.fault flt)

/-- Search frame stack for an active handler implementing `(effect, op)`. -/
def findHandlerFrame (s : State) (effect op : Nat) :
    List Frame → List Frame → Option (List Frame × Frame × List Frame × Activation × InstalledOp)
  | _, [] => none
  | above, f :: below =>
      match f.dest with
      | .handle actId _ =>
          match s.getAct actId with
          | some act =>
              match act.ops.find? (fun o => o.effect == effect && o.name == op) with
              | some iop => some (above, f, below, act, iop)
              | none => findHandlerFrame s effect op (above ++ [f]) below
          | none => findHandlerFrame s effect op (above ++ [f]) below
      | _ => findHandlerFrame s effect op (above ++ [f]) below

def isReuseTokenVal (h : Heap) : Val → Bool
  | .reuseNull => true
  | .obj id =>
      match h.get id with
      | some ⟨_, .reuseToken ..⟩ => true
      | _ => false
  | _ => false

def isAggVal : Val → Bool
  | .agg .. => true
  | _ => false

end Flick.MemoryMachine
