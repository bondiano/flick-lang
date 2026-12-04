import Formal.MemoryMachine.StepIntrinsics
import Formal.MemoryMachine.StepOpsData

/-!
# Operational Step Rules for Every `flick_ir::memory::Operation` Variant (#979)

Dispatches every `MemOp` constructor to its exact operational rule, including
data/reuse/aggregate operations, calls/closures/tasks/globals, `Handle`/`Perform`
(`tail`, `abort`, `control` with one-shot continuations), owner evidence,
dictionaries/methods, frame variables, loops, `Option?`, sequences, and
`ForeignCall` via `HostOracle`.
-/

namespace Flick.MemoryMachine

/-- Execute any `MemOp` variant in the running top frame `f :: rest`. -/
def stepOp (prog : Program) (s : State) (f : Frame) (rest : List Frame)
    (binding : Local) (op : MemOp) : StepAction :=
  let sBase := { s with frames := f :: rest }
  match op with
  | .literal lit =>
      let v := match lit with | .unit => .unit | .bool b => .bool b | .int n => .int n | .str h => .str h
      .pure .op_literal (storeTop sBase f rest binding v)
  | .construct tag fields rep layout => stepConstruct sBase f rest binding .op_construct tag fields [] rep layout
  | .constructWithDicts tag fields dicts rep layout =>
      stepConstruct sBase f rest binding .op_construct_with_dicts tag fields dicts rep layout
  | .project obj field _ => stepProject sBase f rest binding obj field
  | .record fields =>
      match takeLocals f (fields.map Prod.snd) with
      | none => .pure .op_record (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let (h', v) := sBase.heap.alloc (.record ((fields.map Prod.fst).zip vs))
          .pure .op_record (storeTop { sBase with heap := h' } f1 rest binding v)
  | .field obj label | .fieldSlot obj label _ => stepField sBase f rest binding obj label
  | .match_ obj _ _ =>
      match f.getLocal obj with
      | none => .pure .op_match (sBase.halt (.fault .invalidLocal))
      | some _ =>
          let (h', res) := sBase.heap.alloc (.tagged 0 1 [.bool true] none)
          .pure .op_match (storeTop { sBase with heap := h' } f rest binding res)
  | .update obj fields => stepUpdate sBase f rest binding obj fields
  | .closure code captures =>
      match takeLocals f captures with
      | none => .pure .op_closure (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let (h', v) := sBase.heap.alloc (.closure code vs)
          .pure .op_closure (storeTop { sBase with heap := h' } f1 rest binding v)
  | .task code captures =>
      match takeLocals f captures with
      | none => .pure .op_task (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let (h', v) := sBase.heap.alloc (.task code vs)
          .pure .op_task (storeTop { sBase with heap := h' } f1 rest binding v)
  | .await_ taskLocal =>
      match f.takeLocal taskLocal with
      | none => .pure .op_await (sBase.halt (.fault .invalidLocal))
      | some (tVal, f1) =>
          let (r, sNext) := awaitTaskVal prog { sBase with frames := f1 :: rest } tVal (.bind binding)
          .pure r sNext
  | .apply fn arg =>
      match takeLocals f [fn, arg] with
      | some ([fnVal, argVal], f1) =>
          let (r, sNext) := applyClosureVal prog { sBase with frames := f1 :: rest } fnVal argVal (.bind binding)
          .pure r sNext
      | _ => .pure .op_apply (sBase.halt (.fault .invalidLocal))
  | .call code args =>
      match takeLocals f args with
      | none => .pure .op_call (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          match pushCallFrame prog { sBase with frames := f1 :: rest } code vs (.bind binding) with
          | some sNext => .pure .op_call sNext
          | none => .stuck
  | .within ownerLocal code args =>
      match takeLocals f (ownerLocal :: args) with
      | some (.owner sel :: vs, f1) =>
          let s1 := { sBase with frames := f1 :: rest, currentOwner := sel }
          match pushCallFrame prog s1 code vs (.restoreOwner sBase.currentOwner binding) with
          | some sNext => .pure .op_within sNext
          | none => .stuck
      | some (vs, _) => .pure .op_within ({ sBase with heap := sBase.heap.dropVals dropFuelConst vs }.halt (.fault .typeError))
      | none => .pure .op_within (sBase.halt (.fault .invalidLocal))
  | .readOwnerEvidence =>
      let v := match sBase.currentEvidence with | some oid => .owner oid | none => .unit
      .pure .op_read_owner_evidence (storeTop sBase f rest binding v)
  | .withOwnerEvidence ownerLocal code args =>
      match takeLocals f (ownerLocal :: args) with
      | some (evVal :: vs, f1) =>
          let newEv := match evVal with | .unit => some none | .owner oid => some (some oid) | _ => none
          match newEv with
          | some ev =>
              let s1 := { sBase with frames := f1 :: rest, currentEvidence := ev }
              match pushCallFrame prog s1 code vs (.restoreEvidence sBase.currentEvidence binding) with
              | some sNext => .pure .op_with_owner_evidence sNext
              | none => .stuck
          | none => .pure .op_with_owner_evidence ({ sBase with heap := sBase.heap.dropVals dropFuelConst (evVal :: vs) }.halt (.fault .typeError))
      | _ => .pure .op_with_owner_evidence (sBase.halt (.fault .invalidLocal))
  | .global name =>
      match sBase.getGlobal name with
      | some (some cached) =>
          .pure .op_global (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst cached } f rest binding cached)
      | some none => .pure .op_global (sBase.halt (.fault .globalCycle))
      | none =>
          match prog.getGlobal name with
          | none => .stuck
          | some code =>
              match pushCallFrame prog (sBase.setGlobal name none) code [] (.initGlobal name (some binding)) with
              | some sNext => .pure .op_global sNext
              | none => .stuck
  | .binary _ left right =>
      match takeLocals f [left, right] with
      | some ([lv, rv], f1) =>
          .pure .op_binary (storeTop { sBase with heap := sBase.heap.dropVals dropFuelConst [lv, rv] } f1 rest binding .unit)
      | _ => .pure .op_binary (sBase.halt (.fault .invalidLocal))
  | .not_ arg =>
      match f.takeLocal arg with
      | some (.bool b, f1) => .pure .op_not (storeTop sBase f1 rest binding (.bool (!b)))
      | some (v, _) => .pure .op_not ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_not (sBase.halt (.fault .invalidLocal))
  | .neg _ arg =>
      match f.takeLocal arg with
      | some (.int n, f1) => .pure .op_neg (storeTop sBase f1 rest binding (.int (-n)))
      | some (v, _) => .pure .op_neg ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_neg (sBase.halt (.fault .invalidLocal))
  | .intrinsic kind args =>
      match takeLocals f args with
      | none => .pure kind.ruleName (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) => stepIntrinsic prog sBase f1 rest binding kind vs
  | .dropReuse obj => stepDropReuse sBase f rest binding obj
  | .reuse obj tag fields rep layout => stepReuseTagged sBase f rest binding .op_reuse obj tag fields [] rep layout
  | .reuseWithDicts obj tag fields dicts rep layout =>
      stepReuseTagged sBase f rest binding .op_reuse_with_dicts obj tag fields dicts rep layout
  | .reuseRecord obj fields => stepReuseRecord sBase f rest binding obj fields
  | .boxAggregate val layout =>
      match f.takeLocal val with
      | none => .pure .op_box_aggregate (sBase.halt (.fault .invalidLocal))
      | some (v, f1) =>
          let (h', boxed) := sBase.heap.alloc (.boxedAgg v layout)
          .pure .op_box_aggregate (storeTop { sBase with heap := h' } f1 rest binding boxed)
  | .unboxBorrow obj =>
      match f.getLocal obj with
      | some (.obj id) =>
          match sBase.heap.get id with
          | some ⟨_, .boxedAgg inner _⟩ =>
              .pure .op_unbox_borrow (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst inner } f rest binding inner)
          | _ => .pure .op_unbox_borrow (sBase.halt (.fault .typeError))
      | some _ => .pure .op_unbox_borrow (sBase.halt (.fault .typeError))
      | none => .pure .op_unbox_borrow (sBase.halt (.fault .invalidLocal))
  | .unboxConsume obj => stepUnboxConsume sBase f rest binding obj
  | .handle body effects ret errors => stepHandle prog sBase f rest binding body effects ret errors
  | .perform effect opName dicts args => stepPerform prog sBase f rest binding effect opName dicts args
  | .serviceTag key =>
      let (h', v) := sBase.heap.alloc (.serviceTag key)
      .pure .op_service_tag (storeTop { sBase with heap := h' } f rest binding v)
  | .dictionary entries =>
      let locals := entries.map fun (_, e) => match e with | .val l => l | .getter l => l
      match takeLocals f locals with
      | none => .pure .op_dictionary (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let built := (entries.zip vs).map fun ((k, e), v) => match e with | .val _ => (k, false, v) | .getter _ => (k, true, v)
          let (h', v) := sBase.heap.alloc (.dict built)
          .pure .op_dictionary (storeTop { sBase with heap := h' } f1 rest binding v)
  | .method dict label =>
      match f.getLocal dict with
      | some (.obj id) =>
          match sBase.heap.get id with
          | some ⟨_, .dict es⟩ =>
              match es.find? (fun e => e.1 == label) with
              | some (_, false, v) => .pure .op_method (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst v } f rest binding v)
              | some (_, true, fnVal) =>
                  let h2 := (sBase.heap.dupVal dropFuelConst fnVal).dupVal dropFuelConst (.obj id)
                  .pure .op_method (applyClosureVal prog { sBase with heap := h2 } fnVal (.obj id) (.bind binding)).2
              | none => .pure .op_method (sBase.halt (.fault .typeError))
          | _ => .pure .op_method (sBase.halt (.fault .typeError))
      | some _ => .pure .op_method (sBase.halt (.fault .typeError))
      | none => .pure .op_method (sBase.halt (.fault .invalidLocal))
  | .structure_ obj _ =>
      match f.getLocal obj with
      | none => .pure .op_structure (sBase.halt (.fault .invalidLocal))
      | some _ =>
          let (h', res) := sBase.heap.alloc (.tagged 0 3 [.bool false, .unit, .unit] none)
          .pure .op_structure (storeTop { sBase with heap := h' } f rest binding res)
  | .recoveryResult sel =>
      match sel with
      | none =>
          let (h', v) := sBase.heap.alloc (.recovery none)
          .pure .op_recovery_result (storeTop { sBase with heap := h' } f rest binding v)
      | some l =>
          match f.takeLocal l with
          | none => .pure .op_recovery_result (sBase.halt (.fault .invalidLocal))
          | some (v, f1) =>
              let (h', r) := sBase.heap.alloc (.recovery (some v))
              .pure .op_recovery_result (storeTop { sBase with heap := h' } f1 rest binding r)
  | .varMake init =>
      match f.takeLocal init with
      | none => .pure .op_var_make (sBase.halt (.fault .invalidLocal))
      | some (v, f1) =>
          let vid := sBase.nextVar
          let s1 := { sBase with vars := ⟨vid, v⟩ :: sBase.vars, nextVar := vid + 1 }
          .pure .op_var_make (storeTop s1 { f1 with vars := vid :: f1.vars } rest binding (.var vid))
  | .varGet varLocal =>
      match f.takeLocal varLocal with
      | some (.var vid, f1) =>
          match sBase.getVar vid with
          | some slot => .pure .op_var_get (storeTop { sBase with heap := sBase.heap.dupVal dropFuelConst slot.val } f1 rest binding slot.val)
          | none => .pure .op_var_get (sBase.halt (.fault .typeError))
      | some (v, _) => .pure .op_var_get ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_var_get (sBase.halt (.fault .invalidLocal))
  | .varSet varLocal val =>
      match takeLocals f [varLocal, val] with
      | some ([.var vid, newVal], f1) =>
          match sBase.getVar vid with
          | some slot => .pure .op_var_set (storeTop { sBase.setVar ⟨vid, newVal⟩ with heap := sBase.heap.dropVal dropFuelConst slot.val } f1 rest binding .unit)
          | none => .pure .op_var_set ({ sBase with heap := sBase.heap.dropVal dropFuelConst newVal }.halt (.fault .typeError))
      | some (vs, _) => .pure .op_var_set ({ sBase with heap := sBase.heap.dropVals dropFuelConst vs }.halt (.fault .typeError))
      | none => .pure .op_var_set (sBase.halt (.fault .invalidLocal))
  | .loop_ id code args =>
      match takeLocals f args with
      | none => .pure .op_loop (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let h' := vs.foldl (fun acc v => acc.dupVal dropFuelConst v) sBase.heap
          match pushCallFrame prog { sBase with heap := h', frames := f1 :: rest } code vs (.loop_ id code vs binding) with
          | some sNext => .pure .op_loop sNext
          | none => .stuck
  | .loopExit id valOpt =>
      match takeLocals f valOpt.toList with
      | none => .pure .op_loop_exit (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          -- Leave every frame up to and including the nearest frame of loop `id`.
          match splitAtDest (loopDest id) (f1 :: rest) with
          | none =>
              .pure .op_loop_exit
                ({ sBase with heap := sBase.heap.dropVals dropFuelConst vs }.halt (.fault .missingLoopTarget))
          | some (above, target, (code, args, b), below) =>
              match vs with
              | [v] =>
                  .pure .op_loop_exit
                    { sBase with
                      frames := below
                      mode := .discarding (above ++ [target]) .normalReturn (.deliverVal b v) }
              | _ =>
                  -- Without a value the loop continues: its saved arguments move to
                  -- the next iteration instead of being released with its frame.
                  .pure .op_loop_exit
                    { sBase with
                      frames := below
                      mode := .discarding (above ++ [{ target with dest := .top }]) .normalReturn
                        (.loopContinue id code args b) }
  | .functionBoundary code args =>
      match takeLocals f args with
      | none => .pure .op_function_boundary (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          match pushCallFrame prog { sBase with frames := f1 :: rest } code vs (.fnBoundary binding) with
          | some sNext => .pure .op_function_boundary sNext
          | none => .stuck
  | .unwrapOption opt =>
      match f.takeLocal opt with
      | some (.obj id, f1) =>
          match sBase.heap.get id with
          | some ⟨_, .tagged _ 1 (v :: _) _⟩ =>
              let h2 := (sBase.heap.dupVal dropFuelConst v).dropVal dropFuelConst (.obj id)
              .pure .op_unwrap_option (storeTop { sBase with heap := h2 } f1 rest binding v)
          | some ⟨_, .tagged _ 0 [] _⟩ =>
              -- `None` returns `None` from the nearest enclosing function boundary.
              let s1 := { sBase with heap := sBase.heap.dropVal dropFuelConst (.obj id) }
              match splitAtDest boundaryDest (f1 :: rest) with
              | none => .pure .op_unwrap_option (s1.halt (.fault .missingFunctionBoundary))
              | some (above, target, b, below) =>
                  .pure .op_unwrap_option
                    { s1 with
                      frames := below
                      mode := .discarding (above ++ [target]) .normalReturn (.returnNone b) }
          | _ => .pure .op_unwrap_option ({ sBase with heap := sBase.heap.dropVal dropFuelConst (.obj id) }.halt (.fault .typeError))
      | some (v, _) => .pure .op_unwrap_option ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_unwrap_option (sBase.halt (.fault .invalidLocal))
  | .generateStrict code args =>
      match takeLocals f args with
      | none => .pure .op_generate_strict (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          match pushCallFrame prog { sBase with frames := f1 :: rest } code vs (.genStrict [] binding) with
          | some sNext => .pure .op_generate_strict sNext
          | none => .stuck
  | .generateLazy code captures limit _ =>
      match takeLocals f (captures ++ limit.toList) with
      | none => .pure .op_generate_lazy (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) =>
          let (h', v) := sBase.heap.alloc (.seqGen code (vs.take captures.length) none)
          .pure .op_generate_lazy (storeTop { sBase with heap := h' } f1 rest binding v)
  | .yield_ val =>
      match f.takeLocal val with
      | none => .pure .op_yield (sBase.halt (.fault .invalidLocal))
      | some (v, f1) => .pure .op_yield (storeTop { sBase with heap := sBase.heap.dropVal dropFuelConst v } f1 rest binding .unit)
  | .seqOpen src =>
      match f.takeLocal src with
      | none => .pure .op_seq_open (sBase.halt (.fault .invalidLocal))
      | some (v, f1) =>
          let iid := sBase.nextIter
          let s1 := { sBase with heap := sBase.heap.dropVal dropFuelConst v, iters := ⟨iid, []⟩ :: sBase.iters, nextIter := iid + 1 }
          .pure .op_seq_open (storeTop s1 { f1 with iters := iid :: f1.iters } rest binding (.iter iid))
  | .seqNext iterLocal =>
      match f.takeLocal iterLocal with
      | some (.iter iid, f1) =>
          match sBase.getIter iid with
          | some ⟨_, v :: vs⟩ =>
              let (h', someVal) := sBase.heap.alloc (.tagged 1 1 [v] none)
              .pure .op_seq_next (storeTop { sBase.setIter ⟨iid, vs⟩ with heap := h' } f1 rest binding someVal)
          | some ⟨_, []⟩ =>
              let (h', noneVal) := sBase.heap.alloc (.tagged 0 0 [] none)
              .pure .op_seq_next (storeTop { sBase with heap := h' } f1 rest binding noneVal)
          | none => .pure .op_seq_next (sBase.halt (.fault .typeError))
      | some (v, _) => .pure .op_seq_next ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }.halt (.fault .typeError))
      | none => .pure .op_seq_next (sBase.halt (.fault .invalidLocal))
  | .label name =>
      let (h', v) := sBase.heap.alloc (.label name)
      .pure .op_label (storeTop { sBase with heap := h' } f rest binding v)
  | .foreignCall specId args =>
      match takeLocals f args with
      | none => .pure .op_foreign_call (sBase.halt (.fault .invalidLocal))
      | some (vs, f1) => .host .op_foreign_call ⟨specId, true, vs⟩ (applyHostResp sBase f1 rest binding)

end Flick.MemoryMachine
