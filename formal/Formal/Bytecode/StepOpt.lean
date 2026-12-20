import Formal.Bytecode.StepOptDirect

/-!
# Step Helpers & Operational Rules for `#981` Optimization Instructions
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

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
                    | .cell | .cStruct _ => h2.alloc (.tagged tag fvs.length (fvs ++ dvs) layout)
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
  | .listGetBranch dst index list somePc _nonePc =>
      match takeLocals f [index, list] with
      | none => .pure .intrinsic_pure ({ s with frames := f :: rest }.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let h1 := s.heap.dropVals dropFuelConst vs
          let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
          let h3 := h2.dropVal dropFuelConst res
          let f2 := match dst with
            | some d => (jump f1 somePc).setLocal d .unit
            | none => jump f1 somePc
          .pure .intrinsic_pure { s with heap := h3, frames := f2 :: rest }
  | .stringCharCodeAtBranch dst index string somePc _nonePc =>
      match takeLocals f [index, string] with
      | none => .pure .intrinsic_pure ({ s with frames := f :: rest }.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let h1 := s.heap.dropVals dropFuelConst vs
          let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
          let h3 := h2.dropVal dropFuelConst res
          let f2 := match dst with
            | some d => (jump f1 somePc).setLocal d .unit
            | none => jump f1 somePc
          .pure .intrinsic_pure { s with heap := h3, frames := f2 :: rest }
  | .compareOrdBranch left right ltPc _eqPc _gtPc =>
      match takeLocals f [left, right] with
      | none => .pure .intrinsic_pure ({ s with frames := f :: rest }.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let h1 := s.heap.dropVals dropFuelConst vs
          let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
          let h3 := h2.dropVal dropFuelConst res
          .pure .intrinsic_pure { s with heap := h3, frames := jump f1 ltPc :: rest }
  | .seqNextBranch dst iter somePc _nonePc _fallbackPc =>
      let sBase := { s with frames := f :: rest }
      match f.takeLocal iter with
      | some (.iter iid, f1) =>
          match sBase.getIter iid with
          | some ⟨_, v :: vs⟩ =>
              let (h1, someVal) := sBase.heap.alloc (.tagged 1 1 [v] none)
              let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
              let h3 := (h2.dropVal dropFuelConst res).dropVal dropFuelConst someVal
              let f2 := match dst with
                | some d => (jump f1 somePc).setLocal d .unit
                | none => jump f1 somePc
              .pure .op_seq_next
                { sBase.setIter ⟨iid, vs⟩ with heap := h3, frames := f2 :: rest }
          | some ⟨_, []⟩ =>
              let (h1, noneVal) := sBase.heap.alloc (.tagged 0 0 [] none)
              let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
              let h3 := (h2.dropVal dropFuelConst res).dropVal dropFuelConst noneVal
              let f2 := match dst with
                | some d => (jump f1 somePc).setLocal d .unit
                | none => jump f1 somePc
              .pure .op_seq_next { sBase with heap := h3, frames := f2 :: rest }
          | none => .pure .op_seq_next (sBase.halt (.fault .typeError))
      | some (v, _) =>
          .pure .op_seq_next
            ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_seq_next (sBase.halt (.fault .invalidLocal))
  | .hamtGetBranch dst key map somePc _nonePc _fallbackPc =>
      match takeLocals f [key, map] with
      | none => .pure .intrinsic_pure ({ s with frames := f :: rest }.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let h1 := s.heap.dropVals dropFuelConst vs
          let (h2, res) := h1.alloc (.tagged 0 1 [.bool true] none)
          let h3 := h2.dropVal dropFuelConst res
          let f2 := match dst with
            | some d => (jump f1 somePc).setLocal d .unit
            | none => jump f1 somePc
          .pure .intrinsic_pure { s with heap := h3, frames := f2 :: rest }
  | .switchTag obj arms defaultPc =>
      match f.getLocal obj with
      | some _ =>
          let (h1, res) := s.heap.alloc (.tagged 0 1 [.bool true] none)
          let h2 := h1.dropVal dropFuelConst res
          let target := match arms with
            | (_, _, _, t) :: _ => t
            | [] => defaultPc
          .pure .exit_branch_true { s with heap := h2, frames := jump f target :: rest }
      | none => .pure .op_match (s.halt (.fault .invalidLocal))
  | _ => .stuck

end Flick.Bytecode
