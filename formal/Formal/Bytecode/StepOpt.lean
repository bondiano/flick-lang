import Formal.Bytecode.Syntax

/-!
# Step Helpers & Operational Rules for `#981` Optimization Instructions
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- The frame `f` moved to program counter `target` of its function. -/
def jump (f : Frame) (target : Nat) : Frame :=
  { f with pc := f.pc.map fun (code, _) => (code, target) }

def litVal : LitVal → Val
  | .unit => .unit
  | .bool b => .bool b
  | .int n => .int n
  | .str h => .str h

/-- Check all `(global, initCode)` guards of a pooled closed-dictionary entry. -/
def poolGuardsOk (globals : List (Nat × CodeId)) (guards : List (Nat × CodeId)) : Bool :=
  guards.all fun (g, code) =>
    match globals.find? fun p => p.1 == g with
    | some (_, c) => c == code
    | none => false

/-- Materialize entry `idx` of `pool` onto `h` within DAG depth `fuel`. -/
def evalPoolNode : Nat → List BPoolEntry → Heap → Nat → Option (Heap × Val)
  | 0, _, _, _ => none
  | fuel + 1, pool, h, idx =>
      let evalVal (hp : Heap) : BPoolVal → Option (Heap × Val)
        | .imm v => some (hp, litVal v)
        | .staticClosure code => some (hp.alloc (.closure code []))
        | .node child => if child < idx then evalPoolNode fuel pool hp child else none
      let rec evalVals (hp : Heap) : List BPoolVal → Option (Heap × List Val)
        | [] => some (hp, [])
        | v :: vs =>
            match evalVal hp v with
            | none => none
            | some (h1, val) => (evalVals h1 vs).map fun (h2, vals) => (h2, val :: vals)
      let rec evalDict (hp : Heap) :
          List (Nat × Bool × BPoolVal) → Option (Heap × List (Nat × Bool × Val))
        | [] => some (hp, [])
        | (lbl, isG, v) :: rest =>
            match evalVal hp v with
            | none => none
            | some (h1, val) =>
                (evalDict h1 rest).map fun (h2, es) => (h2, (lbl, isG, val) :: es)
      let rec evalRec (hp : Heap) :
          List (Nat × BPoolVal) → Option (Heap × List (Nat × Val))
        | [] => some (hp, [])
        | (lbl, v) :: rest =>
            match evalVal hp v with
            | none => none
            | some (h1, val) =>
                (evalRec h1 rest).map fun (h2, fs) => (h2, (lbl, val) :: fs)
      match pool[idx]? with
      | none => none
      | some entry =>
          match entry.kind with
          | .closure code caps =>
              (evalVals h caps).map fun (h1, vs) => h1.alloc (.closure code vs)
          | .dictionary entries =>
              (evalDict h entries).map fun (h1, es) => h1.alloc (.dict es)
          | .tagged tag fields dicts rep layout =>
              match evalVals h fields with
              | none => none
              | some (h1, fvs) =>
                  (evalVals h1 dicts).map fun (h2, dvs) =>
                    match rep with
                    | .aggregate => (h2, .agg tag fvs.length (fvs ++ dvs))
                    | .cell => h2.alloc (.tagged tag fvs.length (fvs ++ dvs) layout)
          | .record fields =>
              (evalRec h fields).map fun (h1, fs) => h1.alloc (.record fs)

/-- Resolves hoisted non-getter dictionary entries across `[captures..., priorHoisted...]`. -/
def resolveHoisted (h : Heap) (env : List Val) : List (Nat × Nat) → Option (List Val)
  | [] => some []
  | (srcIdx, lbl) :: rest =>
      match env[srcIdx]? with
      | some (.obj id) =>
          match h.get id with
          | some ⟨_, .dict es⟩ =>
              match es.find? (fun e => e.1 == lbl) with
              | some (_, false, v) =>
                  (resolveHoisted h (env ++ [v]) rest).map (v :: ·)
              | _ => none
          | _ => none
      | _ => none

/-- Splits captured values `vs` into `(keptVals, droppedVals)` according to `kept`. -/
def partitionCaptures (vs : List Val) (kept : List Nat) : Option (List Val × List Val) :=
  match kept.mapM (fun idx => vs[idx]?) with
  | none => none
  | some keptVals =>
      let dropped := (List.range vs.length).filterMap fun i =>
        if kept.contains i then none else vs[i]?
      some (keptVals, dropped)

/-- Recognizes a straight-line scalar `Int` `OpClass.tail` handler arm (`params = 2`)
that projects an immutable `Int` capture from `self` (`slot 0`), releases `self`
and the capture temporary, and negates its `Int` argument (`slot 1`). -/
def scalarArmNum (bf : BFunction) : Option Nat :=
  if bf.params == 2 then
    match bf.code with
    | [.projectOwned 2 0 0, .drop 2, .neg 3 num 1, .ret 3] => some num
    | _ => none
  else none

/-- Fast-path register evaluation of `BInstr.performScalar` when the argument is
`Val.int` and the active handler arm for `(effect, op)` is an `OpClass.tail`
closure whose code matches `scalarArmNum` with an immutable `Val.int` capture. -/
def scalarPerformFast (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dst effect op arg : Nat) : Option State :=
  match f.takeLocal arg with
  | some (.int x, f1) =>
      match findHandlerFrame sBase effect op [] (f1 :: rest) with
      | some (_, _, _, _, iop) =>
          match iop.cls, iop.fnVal with
          | .tail, .obj cid =>
              match sBase.heap.get cid with
              | some ⟨rc, .closure armCode [.int _]⟩ =>
                  if rc == 0 then none
                  else
                    match bp.getFunction armCode with
                    | some armFn =>
                        match scalarArmNum armFn with
                        | some _ =>
                            let h' := (sBase.heap.dupVal dropFuelConst (.obj cid)).dropVal
                              dropFuelConst (.obj cid)
                            some
                              { sBase with
                                mode := .running
                                heap := h'
                                currentEvidence := f1.evidence
                                frames := f1.setLocal dst (.int (-x)) :: rest }
                        | none => none
                    | none => none
              | _ => none
          | _, _ => none
      | none => none
  | _ => none

/-- Recognizes a pure `Unit`-argument `OpClass.tail` handler arm (`params = 2`)
that drops `unit` (`slot 1`), projects an immutable `Int` capture from `self`
(`slot 0`), and returns that scalar result. -/
def unitMemoArm (bf : BFunction) : Bool :=
  bf.params == 2 && decide (bf.code = [.drop 1, .projectOwned 2 0 0, .ret 2])

/-- Fast-path evaluation of `BInstr.performUnitMemo` when the argument is
`Val.unit` and the active handler arm for `(effect, op)` is a pure `OpClass.tail`
closure matching `unitMemoArm` with an immutable `Val.int` capture. -/
def unitMemoPerformFast (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dst effect op unit : Nat) : Option State :=
  match f.takeLocal unit with
  | some (.unit, f1) =>
      match findHandlerFrame sBase effect op [] (f1 :: rest) with
      | some (_, _, _, _, iop) =>
          match iop.cls, iop.fnVal with
          | .tail, .obj cid =>
              match sBase.heap.get cid with
              | some ⟨rc, .closure armCode [.int c0]⟩ =>
                  if rc == 0 then none
                  else
                    match bp.getFunction armCode with
                    | some armFn =>
                        if unitMemoArm armFn then
                          let h' := (sBase.heap.dupVal dropFuelConst (.obj cid)).dropVal
                            dropFuelConst (.obj cid)
                          some
                            { sBase with
                              mode := .running
                              heap := h'
                              currentEvidence := f1.evidence
                              frames := f1.setLocal dst (.int c0) :: rest }
                        else none
                    | none => none
              | _ => none
          | _, _ => none
      | none => none
  | _ => none

/-- Recognizes a `try` body wrapper (`params = 2`) that drops `unit` (`slot 1`),
projects its captured argument from `self` (`slot 0`), and tail-calls `calleeCode`. -/
def tryBodyForwardOk (bf : BFunction) (calleeCode : CodeId) : Bool :=
  bf.params == 2 &&
    decide (bf.code = [.drop 1, .projectOwned 2 0 0, .tailCall 3 calleeCode [2], .ret 3])

/-- Fast-path direct callee dispatch under `Dest.catch_` for `BInstr.tryCall`,
eliding the intermediate `bodyCode` wrapper frame on the call stack. -/
def tryCallFast (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) : Option State :=
  if !prependSelf && selCaptures.isEmpty
      && poolGuardsOk bp.globals guardGlobals
      && guardGlobals.all (fun (g, _) => sBase.getGlobal g != some none) then
    match args with
    | [arg] =>
        match f.takeLocal arg with
        | some (argVal, f1) =>
            if !isReuseTokenVal sBase.heap argVal then
              match bp.getFunction bodyCode, bp.getFunction selCode with
              | some bodyFn, some _ =>
                  if tryBodyForwardOk bodyFn calleeCode then
                    let (h1, bVal) := sBase.heap.alloc (.closure bodyCode [argVal])
                    let (h2, sVal) := h1.alloc (.closure selCode [])
                    let h3 := (h2.dupVal dropFuelConst argVal).dropVal dropFuelConst bVal
                    pushCallFrame bp.shell
                      { sBase with heap := h3, frames := jump f1 hitPc :: rest }
                      calleeCode [argVal] (.catch_ sVal dst)
                  else none
              | _, _ => none
            else none
        | none => none
    | _ => none
  else none

/-- Builds a bytecode call frame entering `fn` at `(code, 0)` with `args`. -/
def directEnterFrame (code : CodeId) (fn : BFunction) (args : List Val)
    (dest : Dest) (ev : Option OwnerId) : Option Frame :=
  if fn.params != args.length then none
  else some {
    block := default
    atIdx := 0
    locals := (List.range fn.params).zip args
    vars := []
    iters := []
    dest
    evidence := ev
    pc := some (code, 0)
  }

/-- Pushes a call frame for either a regular bytecode function or a synthesized
direct/scalarized entry point in `bp.directFunctions` (`#1819`). -/
def pushDirectFrame (bp : BProgram) (s : State) (code : CodeId)
    (args : List Val) (dest : Dest) : Option State :=
  match (bp.getFunction code).orElse (fun _ => bp.getDirectFunction code) with
  | none => none
  | some fn =>
      (directEnterFrame code fn args dest s.currentEvidence).map fun fr =>
        { s with mode := .running, frames := fr :: s.frames }

/-- Guarded direct multi-argument call / tail-call fast path (`#1819`). -/
def directCallFast (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dsts : List Nat) (code : Nat) (args : List Nat)
    (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) : Option State :=
  let guardsOk :=
    ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome
    && poolGuardsOk bp.globals guardGlobals
    && guardGlobals.all (fun (g, _) => sBase.getGlobal g != some none)
  if !guardsOk then none
  else
    match takeLocals f args with
    | none => none
    | some (vs, f1) =>
        if !(vs.all (fun v => !isReuseTokenVal sBase.heap v)) then none
        else if isTail && f1.locals.isEmpty && f1.vars.isEmpty && f1.iters.isEmpty then
          pushDirectFrame bp { sBase with frames := rest } code vs f1.dest
        else
          match dsts with
          | [d] =>
              pushDirectFrame bp { sBase with frames := jump f1 hitPc :: rest } code vs (.bind d)
          | _ :: _ :: _ =>
              pushDirectFrame bp { sBase with frames := jump f1 hitPc :: rest } code vs (.bindMulti dsts)
          | [] => none

/-- Delivers a scalarized multi-register return payload into the caller frame (`#1819`). -/
def deliverMultiToFrame (s : State) (dsts : List Local) (vals : List Val) : State :=
  match s.frames with
  | [] => { s with heap := s.heap.dropVals dropFuelConst vals }.halt (.fault .typeError)
  | caller :: rest =>
      if dsts.length == vals.length then
        let caller' := (dsts.zip vals).foldl (fun acc (d, v) => acc.setLocal d v) caller
        { s with frames := caller' :: rest }
      else
        { s with heap := s.heap.dropVals dropFuelConst vals }.halt (.fault .typeError)

/-- Pops the running frame `f` and delivers multiple scalarized return values (`#1819`). -/
def returnMultiFrom (s : State) (f : Frame) (rest : List Frame) (vs : List Val) : StepAction :=
  if !(vs.all (fun v => !isReuseTokenVal s.heap v)) then
    .pure .exit_return (s.halt (.fault .reuseTokenEscape))
  else if !f.locals.isEmpty then
    .pure .exit_return (s.halt (.fault .leftoverLocals))
  else
    let s0 := releaseFrameResources { s with frames := rest } f
    let s1 := { s0 with currentEvidence := rest.head?.bind Frame.evidence }
    match f.dest with
    | .bindMulti dsts => .pure .exit_return (deliverMultiToFrame s1 dsts vs)
    | _ =>
        .pure .exit_return
          ({ s1 with heap := s1.heap.dropVals dropFuelConst vs }.halt (.fault .typeError))

/-- Operational step rules for `#981` and `#1819` bytecode preparation instructions. -/
def stepOpt (bp : BProgram) (s : State) (f : Frame) (rest : List Frame) : BInstr → StepAction
  | .loadPool dst poolId hitPc =>
      match bp.dictPool[poolId]? with
      | some entry =>
          if poolGuardsOk bp.globals entry.guardGlobals
              && entry.guardGlobals.all (fun (g, _) => s.getGlobal g != some none) then
            match evalPoolNode (bp.dictPool.length + 1) bp.dictPool s.heap poolId with
            | some (h', val) =>
                .pure .op_dictionary (storeTop { s with heap := h' } (jump f hitPc) rest dst val)
            | none => .pure .op_dictionary { s with frames := f :: rest }
          else .pure .op_dictionary { s with frames := f :: rest }
      | none => .pure .op_dictionary (s.halt (.fault .invalidCode))
  | .closureSpec dst baseCode specCode captures guardGlobals keptCaptures hoisted hitPc =>
      let sBase := { s with frames := f :: rest }
      let guardsOk :=
        (bp.getFunction specCode).isSome
        && poolGuardsOk bp.globals guardGlobals
        && guardGlobals.all (fun (g, _) => s.getGlobal g != some none)
      match takeLocals f captures with
      | none =>
          if hitPc == 0 then .pure .op_closure (sBase.halt (.fault .invalidLocal))
          else .pure .op_closure sBase
      | some (vs, f1) =>
          if guardsOk && vs.all (fun v => !isReuseTokenVal sBase.heap v) then
            match partitionCaptures vs keptCaptures, resolveHoisted sBase.heap vs hoisted with
            | some (keptVals, droppedVals), some hoistedVals =>
                let h1 := hoistedVals.foldl (fun acc v => acc.dupVal dropFuelConst v) sBase.heap
                let h2 := droppedVals.foldl (fun acc v => acc.dropVal dropFuelConst v) h1
                let (h3, closVal) := h2.alloc (.closure specCode (keptVals ++ hoistedVals))
                let fOut := if hitPc == 0 then f1 else jump f1 hitPc
                .pure .op_closure (storeTop { sBase with heap := h3 } fOut rest dst closVal)
            | _, _ =>
                if hitPc == 0 then
                  let (h', closVal) := sBase.heap.alloc (.closure baseCode vs)
                  .pure .op_closure (storeTop { sBase with heap := h' } f1 rest dst closVal)
                else .pure .op_closure sBase
          else
            if hitPc == 0 then
              let (h', closVal) := sBase.heap.alloc (.closure baseCode vs)
              .pure .op_closure (storeTop { sBase with heap := h' } f1 rest dst closVal)
            else .pure .op_closure sBase
  | .move dst src =>
      match f.takeLocal src with
      | none => .pure .instr_dup (s.halt (.fault .invalidLocal))
      | some (v, f1) =>
          if isReuseTokenVal s.heap v then
            .pure .instr_dup (s.halt (.fault .reuseTokenEscape))
          else
            .pure .instr_dup (storeTop s f1 rest dst v)
  | .jump target =>
      .pure .exit_branch_true { s with frames := jump f target :: rest }
  | .guardInlined callee missPc =>
      let evOk := decide (s.currentEvidence = f.evidence)
      let ok := match callee with
        | none => evOk
        | some (fnSlot, expectedCode) =>
            evOk && match f.getLocal fnSlot with
            | some (.obj oid) =>
                match s.heap.get oid with
                | some ⟨_, .closure code _⟩ =>
                    (bp.getFunction expectedCode).isSome && code == expectedCode
                | _ => false
            | _ => false
      let fOut := if ok then f else jump f missPc
      .pure .op_apply { s with frames := fOut :: rest }
  | .unpackOwned obj reuseDst dsts hitPc =>
      match f.getLocal obj with
      | some (.obj oid) =>
          match s.heap.get oid with
          | some ⟨1, .tagged _ ord fs _⟩ =>
              match dsts.mapM (fun (fIdx, dSlot) =>
                if fIdx < ord then fs[fIdx]?.map (fun v => (dSlot, v)) else none) with
              | some extracted =>
                  if reuseDst.isNone
                      && extracted.all (fun (_, v) => !isReuseTokenVal s.heap v) then
                    match f.takeLocal obj with
                    | some (objVal, f1) =>
                        let h1 := extracted.foldl (fun acc (_, v) => acc.dupVal dropFuelConst v) s.heap
                        let h2 := h1.dropVal dropFuelConst objVal
                        let f2 := extracted.foldl (fun acc (dSlot, v) => acc.setLocal dSlot v) (jump f1 hitPc)
                        .pure .op_project { s with heap := h2, frames := f2 :: rest }
                    | none => .pure .op_project { s with frames := f :: rest }
                  else .pure .op_project { s with frames := f :: rest }
              | none => .pure .op_project { s with frames := f :: rest }
          | _ => .pure .op_project { s with frames := f :: rest }
      | _ => .pure .op_project { s with frames := f :: rest }
  | .performScalar dst effect op arg =>
      let sBase := { s with frames := f :: rest }
      match scalarPerformFast bp sBase f rest dst effect op arg with
      | some sFast => .pure .handler_tail sFast
      | none => stepOp bp.shell s f rest dst (.perform effect op [] [arg])
  | .tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      let sBase := { s with frames := f :: rest }
      match tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
          guardGlobals args selCode selCaptures hitPc with
      | some sFast => .pure .intrinsic_try sFast
      | none => .pure .intrinsic_try sBase
  | .performUnitMemo dst effect op unit =>
      let sBase := { s with frames := f :: rest }
      match unitMemoPerformFast bp sBase f rest dst effect op unit with
      | some sFast => .pure .handler_tail sFast
      | none => stepOp bp.shell s f rest dst (.perform effect op [] [unit])
  | .callDirect dsts code args guardGlobals hitPc =>
      let sBase := { s with frames := f :: rest }
      match directCallFast bp sBase f rest dsts code args guardGlobals hitPc false with
      | some sFast => .pure .op_call sFast
      | none => .pure .op_call sBase
  | .tailCallDirect dsts code args guardGlobals hitPc =>
      let sBase := { s with frames := f :: rest }
      match directCallFast bp sBase f rest dsts code args guardGlobals hitPc true with
      | some sFast => .pure .op_call sFast
      | none => .pure .op_call sBase
  | .returnMulti values =>
      match takeLocals f values with
      | none => .pure .exit_return (s.halt (.fault .invalidLocal))
      | some (vs, f1) => returnMultiFrom s f1 rest vs
  | _ => .stuck

end Flick.Bytecode
