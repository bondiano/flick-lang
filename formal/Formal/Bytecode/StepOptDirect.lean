import Formal.Bytecode.Syntax

/-!
# Shared Frame & Direct-Call Step Helpers for Bytecode Optimizations (`#981`, `#1819`)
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

end Flick.Bytecode
