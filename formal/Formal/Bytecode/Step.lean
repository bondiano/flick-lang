import Formal.Bytecode.Syntax

/-!
# Tier 1 bytecode step relation

The bytecode machine runs on the memory machine's `State`. A bytecode frame
has its function and program counter in `Frame.pc` and keys its locals by
slot. Only a running frame differs: it fetches the instruction at its program
counter, advances it, and executes it on slots. Unwinding, discarding, owner
closing, scheduling, handler search, continuation capture and every operation's
effect on values and the heap are the memory machine's own definitions, run on
the image's program form `BProgram.shell`.

Base instructions execute as the memory operation they encode with slots for
locals and the destination slot as binding, so `stepInstr` adds no semantics of
its own beyond `dup` (which copies one slot into another), `ret` and `branch`.
Fused instructions execute as the instruction sequence they replace.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- A dictionary entry reading slot `s`, a getter when `getter` is set. -/
def _root_.Flick.MemoryMachine.DictEntry.ofSlot (s : Nat) (getter : Bool) : DictEntry :=
  if getter then .getter s else .val s

/-- The frame `f` moved to program counter `target` of its function. -/
def jump (f : Frame) (target : Nat) : Frame :=
  { f with pc := f.pc.map fun (code, _) => (code, target) }

/-- Pop the running frame `f` (with `v` already taken) and return `v`, as the
memory machine's `Return` exit does. -/
def returnFrom (prog : Program) (s : State) (f : Frame) (rest : List Frame) (v : Val) :
    StepAction :=
  if isReuseTokenVal s.heap v then
    .pure .exit_return (s.halt (.fault .reuseTokenEscape))
  else if !f.locals.isEmpty then
    .pure .exit_return (s.halt (.fault .leftoverLocals))
  else
    let s0 := releaseFrameResources { s with frames := rest } f
    let s1 := { s0 with currentEvidence := rest.head?.bind Frame.evidence }
    let (r, s2) := stepReturn prog s1 f.dest v
    .pure r s2

/-- Branch on `v`, as the memory machine's `Branch` exit does. -/
def branchOn (s : State) (f : Frame) (rest : List Frame) (v : Val) (thenPc elsePc : Nat) :
    StepAction :=
  match v with
  | .bool true => .pure .exit_branch_true { s with frames := jump f thenPc :: rest }
  | .bool false => .pure .exit_branch_false { s with frames := jump f elsePc :: rest }
  | v =>
      let h' := s.heap.dropVal dropFuelConst v
      .pure .exit_branch_false ({ s with heap := h' }.halt (.fault .typeError))

/-! ## Fused instructions -/

def litVal : LitVal → Val
  | .unit => .unit
  | .bool b => .bool b
  | .int n => .int n
  | .str h => .str h

/-- The value of a fused operand, the frame after reading it, and the heap
after the read: a slot is taken, a frame variable is read as `ReadCell` reads
it, and an immediate is the literal `Literal` would have stored. -/
def readSource (h : Heap) (vars : List VarSlot) (f : Frame) : Source → Option (Val × Frame × Heap)
  | .slot x => (f.takeLocal x).map fun (v, f1) => (v, f1, h)
  | .cell var =>
      match f.getLocal var with
      | some (.var vid) =>
          (vars.find? fun v => v.id == vid).map fun slot => (slot.val, f, h.dupVal dropFuelConst slot.val)
      | _ => none
  | .imm v => some (litVal v, f, h)

/-- `Binary` over two fused operands: both are released and the abstract
result is `()`, as for every memory machine `Binary`. -/
def computeSources (s : State) (f : Frame) (l r : Source) : Option (Frame × Heap) :=
  match readSource s.heap s.vars f l with
  | none => none
  | some (lv, f1, h1) =>
      match readSource h1 s.vars f1 r with
      | none => none
      | some (rv, f2, h2) => some (f2, h2.dropVals dropFuelConst [lv, rv])

/-- `VarSet` of variable `vid` to `val` over heap `h`, followed by `Drop` of
its `()` result. -/
def setVarTo (s : State) (h : Heap) (f : Frame) (rest : List Frame) (vid : VarId) (val : Val) :
    StepAction :=
  match s.getVar vid with
  | some slot =>
      .pure .op_var_set
        { s.setVar ⟨vid, val⟩ with heap := h.dropVal dropFuelConst slot.val, frames := f :: rest }
  | none => .pure .op_var_set ({ s with heap := h.dropVal dropFuelConst val }.halt (.fault .typeError))

/-- Field `i` of a projected value, as `Project` reads it. -/
def projectField (h : Heap) : Val → Nat → Option Val
  | .agg _ _ fs, i => fs[i]?
  | .obj id, i =>
      match h.get id with
      | some ⟨_, .tagged _ _ fs _⟩ | some ⟨_, .closure _ fs⟩ | some ⟨_, .task _ fs⟩ => fs[i]?
      | _ => none
  | _, _ => none

/-- `Match` into a fresh result followed by projecting and releasing its flag:
the memory machine's `Match` result holds `true`. -/
def matchFlagVal (s : State) (f : Frame) (obj : Nat) : Option (Val × Heap) :=
  match f.getLocal obj with
  | none => none
  | some _ =>
      let (h1, res) := s.heap.alloc (.tagged 0 1 [.bool true] none)
      some (.bool true, h1.dropVal dropFuelConst res)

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

/-- One fused instruction on the running frame `f` (already advanced). -/
def stepFused (bp : BProgram) (s : State) (f : Frame) (rest : List Frame) : BInstr → StepAction
  | .compute dst _ l r =>
      match computeSources s f l r with
      | none => .pure .op_binary (s.halt (.fault .typeError))
      | some (f1, h) => .pure .op_binary (storeTop { s with heap := h } f1 rest dst .unit)
  | .compareBranch _ l r thenPc elsePc =>
      match computeSources s f l r with
      | none => .pure .op_binary (s.halt (.fault .typeError))
      | some (f1, h) => branchOn { s with heap := h } f1 rest .unit thenPc elsePc
  | .readCell dst var =>
      match f.getLocal var with
      | some (.var vid) =>
          match s.getVar vid with
          | some slot =>
              .pure .op_var_get
                (storeTop { s with heap := s.heap.dupVal dropFuelConst slot.val } f rest dst slot.val)
          | none => .pure .op_var_get (s.halt (.fault .typeError))
      | some _ => .pure .op_var_get (s.halt (.fault .typeError))
      | none => .pure .op_var_get (s.halt (.fault .invalidLocal))
  | .writeCell var val =>
      match takeLocals f [var, val] with
      | some ([.var vid, v], f1) => setVarTo s s.heap f1 rest vid v
      | some (vs, _) =>
          .pure .op_var_set ({ s with heap := s.heap.dropVals dropFuelConst vs }.halt (.fault .typeError))
      | none => .pure .op_var_set (s.halt (.fault .invalidLocal))
  | .updateCell var _ r =>
      match computeSources s f (.cell var) r with
      | none => .pure .op_binary (s.halt (.fault .typeError))
      | some (f1, h) =>
          match f1.takeLocal var with
          | some (.var vid, f2) => setVarTo s h f2 rest vid .unit
          | some (v, _) =>
              .pure .op_var_set ({ s with heap := h.dropVal dropFuelConst v }.halt (.fault .typeError))
          | none => .pure .op_var_set (s.halt (.fault .invalidLocal))
  | .projectOwned dst obj field =>
      match f.takeLocal obj with
      | some (v, f1) =>
          match projectField s.heap v field with
          | some fv =>
              let h' := (s.heap.dupVal dropFuelConst fv).dropVal dropFuelConst v
              .pure .op_project (storeTop { s with heap := h' } f1 rest dst fv)
          | none => .pure .op_project (s.halt (.fault .typeError))
      | none => .pure .op_project (s.halt (.fault .invalidLocal))
  | .matchFlag dst obj _ =>
      match matchFlagVal s f obj with
      | some (v, h) => .pure .op_match (storeTop { s with heap := h } f rest dst v)
      | none => .pure .op_match (s.halt (.fault .invalidLocal))
  | .matchBranch obj _ thenPc elsePc =>
      match matchFlagVal s f obj with
      | some (v, h) => branchOn { s with heap := h } f rest v thenPc elsePc
      | none => .pure .op_match (s.halt (.fault .invalidLocal))
  | .retUnit => returnFrom bp.shell s f rest .unit
  | .tailCall dst code args =>
      match takeLocals f args with
      | some (vs, f1) =>
          -- An otherwise empty frame is replaced by the callee, which returns
          -- straight to its caller; any other frame makes an ordinary call.
          if f1.locals.isEmpty && f1.vars.isEmpty && f1.iters.isEmpty then
            match pushCallFrame bp.shell { s with frames := rest } code vs f1.dest with
            | some s' => .pure .op_call s'
            | none => .stuck
          else stepOp bp.shell s f rest dst (.call code args)
      | none => .pure .op_call (s.halt (.fault .invalidLocal))
  | .tailApply dst fn arg =>
      match takeLocals f [fn, arg] with
      | some ([fnVal, argVal], f1) =>
          if f1.locals.isEmpty && f1.vars.isEmpty && f1.iters.isEmpty then
            .pure .op_apply (applyClosureVal bp.shell { s with frames := rest } fnVal argVal f1.dest).2
          else stepOp bp.shell s f rest dst (.apply fn arg)
      | _ => .pure .op_apply (s.halt (.fault .invalidLocal))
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
  | _ => .stuck

/-! ## Base instructions -/

/-- One instruction on the running frame `f`, already advanced past it. -/
def stepInstr (bp : BProgram) (s : State) (f : Frame) (rest : List Frame) : BInstr → StepAction
  | .literal dst v => stepOp bp.shell s f rest dst (.literal v)
  | .label dst name => stepOp bp.shell s f rest dst (.label name)
  | .serviceTag dst key => stepOp bp.shell s f rest dst (.serviceTag key)
  | .readOwnerEvidence dst => stepOp bp.shell s f rest dst .readOwnerEvidence
  | .dup src dst =>
      match f.getLocal src with
      | none => .pure .instr_dup (s.halt (.fault .invalidLocal))
      | some v =>
          if isReuseTokenVal s.heap v then
            .pure .instr_dup (s.halt (.fault .reuseTokenEscape))
          else
            let h' := s.heap.dupVal dropFuelConst v
            .pure .instr_dup (storeTop { s with heap := h' } f rest dst v)
  | .drop src =>
      match f.takeLocal src with
      | none => .pure .instr_drop (s.halt (.fault .invalidLocal))
      | some (v, f1) =>
          let h' := s.heap.dropVal dropFuelConst v
          .pure .instr_drop { s with heap := h', frames := f1 :: rest }
  | .binary dst op l r => stepOp bp.shell s f rest dst (.binary op l r)
  | .not_ dst src => stepOp bp.shell s f rest dst (.not_ src)
  | .neg dst num src => stepOp bp.shell s f rest dst (.neg num src)
  | .intrinsic dst kind args => stepOp bp.shell s f rest dst (.intrinsic kind args)
  -- These four leave the frame; the slot Rust reserves for them is never written.
  | .raise src => stepOp bp.shell s f rest 0 (.intrinsic .raise [src])
  | .die src => stepOp bp.shell s f rest 0 (.intrinsic .effectDie [src])
  | .failureRethrow src => stepOp bp.shell s f rest 0 (.intrinsic .failureRethrow [src])
  | .matchFail => stepOp bp.shell s f rest 0 (.intrinsic .matchFail [])
  | .construct dst tag fields dicts rep layout =>
      stepOp bp.shell s f rest dst (.constructWithDicts tag fields dicts rep layout)
  | .dropReuse dst obj => stepOp bp.shell s f rest dst (.dropReuse obj)
  | .reuse dst obj tag fields dicts layout =>
      stepOp bp.shell s f rest dst (.reuseWithDicts obj tag fields dicts .cell layout)
  | .reuseRecord dst obj fields => stepOp bp.shell s f rest dst (.reuseRecord obj fields)
  | .boxAggregate dst val layout => stepOp bp.shell s f rest dst (.boxAggregate val layout)
  | .unboxBorrow dst obj => stepOp bp.shell s f rest dst (.unboxBorrow obj)
  | .unboxConsume dst obj => stepOp bp.shell s f rest dst (.unboxConsume obj)
  | .project dst obj field => stepOp bp.shell s f rest dst (.project obj field .cell)
  | .record dst fields => stepOp bp.shell s f rest dst (.record fields)
  | .field _ dst obj label => stepOp bp.shell s f rest dst (.field obj label)
  | .fieldSlot dst obj label slot => stepOp bp.shell s f rest dst (.fieldSlot obj label slot)
  | .update dst obj fields => stepOp bp.shell s f rest dst (.update obj fields)
  | .match_ dst obj pat => stepOp bp.shell s f rest dst (.match_ obj pat .cell)
  | .closure dst code captures => stepOp bp.shell s f rest dst (.closure code captures)
  | .apply dst fn arg => stepOp bp.shell s f rest dst (.apply fn arg)
  | .call dst code args => stepOp bp.shell s f rest dst (.call code args)
  | .global dst name => stepOp bp.shell s f rest dst (.global name)
  | .dictionary dst entries =>
      stepOp bp.shell s f rest dst
        (.dictionary (entries.map fun e => (e.1, DictEntry.ofSlot e.2.1 e.2.2)))
  | .method dst dict label => stepOp bp.shell s f rest dst (.method dict label)
  | .structure_ dst obj expected => stepOp bp.shell s f rest dst (.structure_ obj expected)
  | .varMake dst src => stepOp bp.shell s f rest dst (.varMake src)
  | .varGet dst var => stepOp bp.shell s f rest dst (.varGet var)
  | .varSet dst var val => stepOp bp.shell s f rest dst (.varSet var val)
  | .loop_ dst id code args => stepOp bp.shell s f rest dst (.loop_ id code args)
  | .loopExit id val => stepOp bp.shell s f rest 0 (.loopExit id val)
  | .functionBoundary dst code args => stepOp bp.shell s f rest dst (.functionBoundary code args)
  | .unwrapOption dst opt => stepOp bp.shell s f rest dst (.unwrapOption opt)
  | .handle dst body ops ret errors =>
      stepOp bp.shell s f rest dst (.handle body [⟨0, ops⟩] ret errors)
  | .perform dst effect op dicts args => stepOp bp.shell s f rest dst (.perform effect op dicts args)
  | .task dst code captures => stepOp bp.shell s f rest dst (.task code captures)
  | .await_ dst task => stepOp bp.shell s f rest dst (.await_ task)
  | .within dst owner code args => stepOp bp.shell s f rest dst (.within owner code args)
  | .withOwnerEvidence dst owner code args =>
      stepOp bp.shell s f rest dst (.withOwnerEvidence owner code args)
  | .generateStrict dst code args => stepOp bp.shell s f rest dst (.generateStrict code args)
  | .generateLazy dst code captures limit =>
      stepOp bp.shell s f rest dst (.generateLazy code captures limit false)
  | .yield_ dst val => stepOp bp.shell s f rest dst (.yield_ val)
  | .seqOpen dst src => stepOp bp.shell s f rest dst (.seqOpen src)
  | .seqNext dst iter => stepOp bp.shell s f rest dst (.seqNext iter)
  | .recovery dst selected => stepOp bp.shell s f rest dst (.recoveryResult selected)
  | .ret value =>
      match f.takeLocal value with
      | none => .pure .exit_return (s.halt (.fault .invalidLocal))
      | some (v, f1) => returnFrom bp.shell s f1 rest v
  | .branch cond thenPc elsePc =>
      match f.takeLocal cond with
      | some (v, f1) => branchOn s f1 rest v thenPc elsePc
      | none => .pure .exit_branch_false (s.halt (.fault .invalidLocal))
  | i => stepFused bp s f rest i

/-- One step of the running bytecode frame. -/
def stepCode (bp : BProgram) (s : State) : StepAction :=
  match s.frames with
  | [] =>
      if s.runQueue.isEmpty then .pure .halt_ok (s.halt (.returned .unit))
      else .pure .fiber_complete { s with mode := .scheduling }
  | frame :: rest =>
      match frame.pc with
      | some (code, pc) =>
          match bp.instrAt code pc with
          | some instr => stepInstr bp s { frame with pc := some (code, pc + 1) } rest instr
          | none => .pure .halt_fault (s.halt (.fault .invalidCode))
      | none => .pure .halt_fault (s.halt (.fault .invalidCode))

/-- One deterministic step of the bytecode machine before host resolution. -/
def stepByte (bp : BProgram) (s : State) : StepAction :=
  stepWith bp.shell (stepCode bp) s

end Flick.Bytecode
