import Formal.MemoryMachine.StepBase

/-!
# Data, Reuse, and Aggregate Operation Semantics (#979)

Covers constructors, `ConstructWithDicts`, unboxed aggregates, `Project`,
`Record`, `Field`, `Match`, `Update`, `DropReuse`, `Reuse`, `ReuseWithDicts`,
`ReuseRecord`, `BoxAggregate`, `UnboxBorrow`, and `UnboxConsume`.
-/

namespace Flick.MemoryMachine

def stepConstruct (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (rule : RuleName) (tag : Nat) (fields dicts : List Local) (rep : ValueRep)
    (layout : Option CellLayout) : StepAction :=
  match takeLocals f (fields ++ dicts) with
  | none => .pure rule (sBase.halt (.fault .invalidLocal))
  | some (vs, f1) =>
      match rep with
      | .aggregate => .pure rule (storeTop sBase f1 rest binding (.agg tag fields.length vs))
      | .cell | .cStruct _ =>
          let (h', v) := sBase.heap.alloc (.tagged tag fields.length vs layout)
          .pure rule (storeTop { sBase with heap := h' } f1 rest binding v)

def stepProject (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) (field : Nat) : StepAction :=
  match f.getLocal obj with
  | none => .pure .op_project (sBase.halt (.fault .invalidLocal))
  | some (.agg _ _ fs) =>
      match fs[field]? with
      | some fv => .pure .op_project (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst fv } f rest binding fv)
      | none => .pure .op_project (sBase.halt (.fault .typeError))
  | some (.obj id) =>
      match sBase.heap.get id with
      | some ⟨_, .tagged _ _ fs _⟩ | some ⟨_, .closure _ fs⟩ | some ⟨_, .task _ fs⟩ =>
          match fs[field]? with
          | some fv => .pure .op_project (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst fv } f rest binding fv)
          | none => .pure .op_project (sBase.halt (.fault .typeError))
      | _ => .pure .op_project (sBase.halt (.fault .typeError))
  | some _ => .pure .op_project (sBase.halt (.fault .typeError))

def stepField (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) (label : Nat) : StepAction :=
  match f.getLocal obj with
  | none => .pure .op_field (sBase.halt (.fault .invalidLocal))
  | some (.obj id) =>
      match sBase.heap.get id with
      | some ⟨_, .record fs⟩ =>
          match fs.find? (fun p => p.1 == label) with
          | some (_, fv) => .pure .op_field (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst fv } f rest binding fv)
          | none => .pure .op_field (sBase.halt (.fault .typeError))
      | some ⟨_, .foreign hid⟩ =>
          .host .op_field ⟨3000 + label, true, [.obj hid]⟩ (applyHostResp sBase f rest binding)
      | _ => .pure .op_field (sBase.halt (.fault .typeError))
  | some _ => .pure .op_field (sBase.halt (.fault .typeError))

def stepUpdate (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) (fields : List (Nat × Local)) : StepAction :=
  match takeLocals f (obj :: fields.map Prod.snd) with
  | some (baseVal :: repls, f1) =>
      let updates := (fields.map Prod.fst).zip repls
      match baseVal with
      | .obj id =>
          match sBase.heap.get id with
          | some ⟨rc, .record oldFs⟩ =>
              let merged := oldFs.map fun (k, oldV) =>
                match updates.find? (fun u => u.1 == k) with
                | some (_, newV) => (k, newV)
                | none => (k, oldV)
              if rc == 1 then
                let h' := sBase.heap.set id ⟨1, .record merged⟩
                .pure .op_update (storeTop { sBase with heap := h' } f1 rest binding (.obj id))
              else
                let (h2, newObj) := (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.record merged)
                .pure .op_update (storeTop { sBase with heap := h2 } f1 rest binding newObj)
          | _ => .pure .op_update ({ sBase with heap := sBase.heap.dropVals dropFuelConst (baseVal :: repls) }.halt (.fault .typeError))
      | _ => .pure .op_update ({ sBase with heap := sBase.heap.dropVals dropFuelConst (baseVal :: repls) }.halt (.fault .typeError))
  | _ => .pure .op_update (sBase.halt (.fault .invalidLocal))

def stepDropReuse (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) : StepAction :=
  match f.takeLocal obj with
  | none => .pure .op_drop_reuse (sBase.halt (.fault .invalidLocal))
  | some (v, f1) =>
      if isAggVal v then
        .pure .op_drop_reuse ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .aggregateReuseCandidate))
      else match v with
        | .obj id =>
            match sBase.heap.get id with
            | some ⟨1, .tagged _ _ fs lay⟩ =>
                let h2 := (sBase.heap.set id ⟨1, .reuseToken .tagged fs.length lay⟩).dropVals dropFuelConst fs
                .pure .op_drop_reuse (storeTop { sBase with heap := h2 } f1 rest binding (.obj id))
            | some ⟨1, .record fs⟩ =>
                let h2 := (sBase.heap.set id ⟨1, .reuseToken .record fs.length none⟩).dropVals dropFuelConst (fs.map Prod.snd)
                .pure .op_drop_reuse (storeTop { sBase with heap := h2 } f1 rest binding (.obj id))
            | _ =>
                let h' := sBase.heap.dropVal dropFuelConst (.obj id)
                .pure .op_drop_reuse (storeTop { sBase with heap := h' } f1 rest binding .reuseNull)
        | _ => .pure .op_drop_reuse (storeTop sBase f1 rest binding .reuseNull)

def stepReuseTagged (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (rule : RuleName) (obj : Local) (tag : Nat) (fields dicts : List Local) (rep : ValueRep)
    (layout : Option CellLayout) : StepAction :=
  if rep != .cell then .pure rule (sBase.halt (.fault .aggregateReuseCandidate))
  else match takeLocals f (obj :: fields ++ dicts) with
    | some (cand :: allFs, f1) =>
        if isAggVal cand then
          .pure rule ({ sBase with heap := sBase.heap.dropVals dropFuelConst (cand :: allFs) }.halt (.fault .aggregateReuseCandidate))
        else
          let (h', res) := match cand with
            | .obj id =>
                match sBase.heap.get id with
                | some ⟨1, .reuseToken .tagged cap lay⟩ =>
                    if cap == allFs.length && lay == layout then
                      (sBase.heap.set id ⟨1, .tagged tag fields.length allFs layout⟩, .obj id)
                    else (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.tagged tag fields.length allFs layout)
                | some ⟨1, .tagged _ _ oldFs lay⟩ =>
                    if oldFs.length == allFs.length && lay == layout then
                      ((sBase.heap.set id ⟨1, .tagged tag fields.length allFs layout⟩).dropVals dropFuelConst oldFs, .obj id)
                    else (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.tagged tag fields.length allFs layout)
                | _ => (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.tagged tag fields.length allFs layout)
            | _ => sBase.heap.alloc (.tagged tag fields.length allFs layout)
          .pure rule (storeTop { sBase with heap := h' } f1 rest binding res)
    | _ => .pure rule (sBase.halt (.fault .invalidLocal))

def stepReuseRecord (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) (fields : List (Nat × Local)) : StepAction :=
  match takeLocals f (obj :: fields.map Prod.snd) with
  | some (cand :: vs, f1) =>
      let pairs := (fields.map Prod.fst).zip vs
      let (h', res) := match cand with
        | .obj id =>
            match sBase.heap.get id with
            | some ⟨1, .reuseToken .record cap _⟩ =>
                if cap == pairs.length then (sBase.heap.set id ⟨1, .record pairs⟩, .obj id)
                else (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.record pairs)
            | _ => (sBase.heap.dropVal dropFuelConst (.obj id)).alloc (.record pairs)
        | _ => sBase.heap.alloc (.record pairs)
      .pure .op_reuse_record (storeTop { sBase with heap := h' } f1 rest binding res)
  | _ => .pure .op_reuse_record (sBase.halt (.fault .invalidLocal))

def stepUnboxConsume (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (obj : Local) : StepAction :=
  match f.takeLocal obj with
  | some (.obj id, f1) =>
      match sBase.heap.get id with
      | some ⟨1, .boxedAgg inner _⟩ =>
          .pure .op_unbox_consume (storeTop { sBase with heap := sBase.heap.remove id } f1 rest binding inner)
      | some ⟨_, .boxedAgg inner _⟩ =>
          let h2 := (sBase.heap.dupVal dropFuelConst inner).dropVal dropFuelConst (.obj id)
          .pure .op_unbox_consume (storeTop { sBase with heap := h2 } f1 rest binding inner)
      | _ => .pure .op_unbox_consume ({ sBase with heap := sBase.heap.dropVal dropFuelConst (.obj id) }.halt (.fault .typeError))
  | some (v, _) => .pure .op_unbox_consume ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
  | none => .pure .op_unbox_consume (sBase.halt (.fault .invalidLocal))

/-- The operation `sp` installed with handler function `v`. -/
def HandlerOp.install (sp : HandlerOp) (v : Val) : InstalledOp :=
  { effect := sp.effect, name := sp.name, cls := sp.cls, dicts := sp.dicts, arity := sp.arity, fnVal := v }

def stepHandle (prog : Program) (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (body : Local) (effects : List HandlerEffect) (ret errors : Option Local) : StepAction :=
  let opLocals := effects.flatMap fun e => e.ops.map HandlerOp.fnLocal
  match takeLocals f (body :: opLocals ++ ret.toList ++ errors.toList) with
  | some (bodyVal :: restVals, f1) =>
      let opSpecs := effects.flatMap HandlerEffect.ops
      let opVals := restVals.take opSpecs.length
      let tailVals := restVals.drop opSpecs.length
      let retVal := if ret.isSome then tailVals.head? else none
      let errVal := if errors.isSome then (if ret.isSome then (tailVals.drop 1).head? else tailVals.head?) else none
      let installed := (opSpecs.zip opVals).map fun sv => sv.1.install sv.2
      let aid := sBase.nextAct
      let act : Activation := { id := aid, ops := installed, retFn := retVal, errFn := errVal, owner := sBase.currentOwner }
      let s1 := { sBase with frames := f1 :: rest, activations := act :: sBase.activations, nextAct := aid + 1 }
      .pure .op_handle (applyClosureVal prog s1 bodyVal .unit (.handle aid binding)).2
  | _ => .pure .op_handle (sBase.halt (.fault .invalidLocal))

def stepPerform (prog : Program) (sBase : State) (f : Frame) (rest : List Frame) (binding : Local)
    (effect opName : Nat) (dicts args : List Local) : StepAction :=
  match takeLocals f (dicts ++ args) with
  | none => .pure .op_perform (sBase.halt (.fault .invalidLocal))
  | some (vals, f1) =>
      match findHandlerFrame sBase effect opName [] (f1 :: rest) with
      | none =>
          -- The operands are consumed and released; unwinding starts from the
          -- frame without them.
          .pure .op_perform
            ({ sBase with heap := sBase.heap.dropVals dropFuelConst vals, frames := f1 :: rest }.enterUnwind
              (.die .missingHandler))
      | some (above, hFrame, below, act, iop) =>
          let s1 := { sBase with heap := sBase.heap.dupVal dropFuelConst iop.fnVal }
          let hBind := match hFrame.dest with | .handle _ hb => hb | _ => binding
          match iop.cls with
          | .tail =>
              .pure .handler_tail (applyClosureVal prog { s1 with frames := f1 :: rest } iop.fnVal (vals.headD .unit) (.bind binding)).2
          | .abort =>
              let s2 := { s1.removeAct act.id with frames := below, currentOwner := act.owner }
              .pure .handler_abort { s2 with mode := .discarding (above ++ [hFrame]) .abortDiscontinue (.invokeAbort iop.fnVal vals hBind) }
          | .control =>
              let cid := s1.nextCont
              let s2 := { s1.setCont cid (.live (above ++ [hFrame]) s1.currentOwner binding) with
                nextCont := cid + 1, frames := below, currentOwner := act.owner }
              .pure .handler_control (applyClosureVal prog s2 iop.fnVal (.cont cid) (.discontinue cid hBind)).2

end Flick.MemoryMachine
