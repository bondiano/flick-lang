import Formal.MemoryMachine.Syntax

/-!
# Full Memory IR Machine State, Heap, Owners, Handlers, Fibers, and Host Oracle (#979)

Models the complete runtime state of the Tier 0 counted memory machine:
- owned runtime values (`Val`) including heap objects, unboxed aggregates,
  reuse tokens, `Ref` cells, frame `Var`s, `Lazy` cells, `Arena`/`ArenaView`,
  one-shot continuations, and fibers;
- reference-counted heap (`Heap`) with `alloc`, `dup`, `drop`, `dropReuse`,
  `reuseTagged`, `reuseRecord`, `boxAggregate`, `unboxBorrow`, `unboxConsume`;
- C0–C6 owner/scope lifecycle (`OwnerPhase`, `OwnerRecord`, `FinalizerEntry`,
  `ArenaRecord`, `ExitPath`, `FinalizerEvent`);
- effect handler activations (`Activation`), one-shot continuations (`ContState`);
- cooperative fiber scheduler state (`FiberState`, `runQueue`);
- explicit host oracle relation (`HostOracle`) with determinism and totality predicates.
-/

namespace Flick.MemoryMachine

/-- Exit paths that trigger scope/owner closing and LIFO finalization. -/
inductive ExitPath where
  | normalReturn
  | raiseUnwind
  | abortDiscontinue
  | cancellation
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Reuse-token storage kind, matching `Data::ReuseToken`. -/
inductive ReuseKind where
  | tagged
  | record
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Runtime values of the memory machine. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | str (hash : Nat)
  | obj (id : ObjId)
  | cell (id : CellId)
  | owner (id : OwnerId)
  | arena (id : ArenaId)
  | arenaView (aid : ArenaId) (slot : Nat)
  | var (id : VarId)
  | lazy (id : LazyId)
  | iter (id : IterId)
  | cont (id : ContId)
  | fiber (id : FiberId)
  | agg (tag : Nat) (ordCount : Nat) (fields : List Val)
  | reuseNull
  deriving Repr, BEq, Inhabited

/-- Heap-allocated counted object payloads. -/
inductive HeapObj where
  | tagged (tag : Nat) (ordCount : Nat) (fields : List Val) (layout : Option CellLayout)
  | record (fields : List (Nat × Val))
  | closure (code : CodeId) (captures : List Val)
  | task (code : CodeId) (captures : List Val)
  | boxedAgg (inner : Val) (layout : Option CellLayout)
  | reuseToken (kind : ReuseKind) (cap : Nat) (layout : Option CellLayout)
  | dict (entries : List (Nat × Bool × Val))
  | serviceTag (key : Nat)
  | label (name : Nat)
  | seqGen (code : CodeId) (captures : List Val) (limit : Option Nat)
  | recovery (selected : Option Val)
  | layer (services : List (Nat × Val))
  | exitVal (isOk : Bool) (payload : Val)
  | foreign (handleId : Nat)
  deriving Repr, BEq, Inhabited

/-- Reference-counted heap slot. -/
structure HeapEntry where
  rc : Nat
  obj : HeapObj
  deriving Repr, BEq, Inhabited

/-- Counted heap with fresh object ID counter. -/
structure Heap where
  nextId : ObjId
  slots : List (ObjId × HeapEntry)
  deriving Repr, BEq, Inhabited

def Heap.empty : Heap := ⟨0, []⟩

def Heap.get (h : Heap) (id : ObjId) : Option HeapEntry :=
  (h.slots.find? fun p => p.1 == id).map Prod.snd

def Heap.set (h : Heap) (id : ObjId) (entry : HeapEntry) : Heap :=
  ⟨h.nextId, (id, entry) :: h.slots.filter (fun p => p.1 != id)⟩

def Heap.remove (h : Heap) (id : ObjId) : Heap :=
  ⟨h.nextId, h.slots.filter (fun p => p.1 != id)⟩

def Heap.alloc (h : Heap) (obj : HeapObj) : Heap × Val :=
  let id := h.nextId
  (⟨id + 1, (id, ⟨1, obj⟩) :: h.slots⟩, .obj id)

def Heap.incRc (h : Heap) (id : ObjId) : Heap :=
  match h.get id with
  | none => h
  | some e => h.set id ⟨e.rc + 1, e.obj⟩

/-- Retains any heap references owned by `v` (immediate aggregates touch no heap). -/
def Heap.dupVal (fuel : Nat) (h : Heap) : Val → Heap
  | .obj id => h.incRc id
  | .agg _ _ fields =>
      match fuel with
      | 0 => h
      | f + 1 => fields.foldl (fun acc v => acc.dupVal f v) h
  | _ => h

/-- Child values owned inside a heap object, released when `rc` reaches `0`. -/
def HeapObj.children : HeapObj → List Val
  | .tagged _ _ fs _ => fs
  | .record fs => fs.map Prod.snd
  | .closure _ cs => cs
  | .task _ cs => cs
  | .boxedAgg inner _ => [inner]
  | .reuseToken .. => []
  | .dict es => es.map (fun e => e.2.2)
  | .serviceTag _ => []
  | .label _ => []
  | .seqGen _ cs _ => cs
  | .recovery (some v) => [v]
  | .recovery none => []
  | .layer ss => ss.map Prod.snd
  | .exitVal _ v => [v]
  | .foreign _ => []

/-- Releases one reference to `v`, recursively dropping children when `rc = 1`. -/
def Heap.dropVal (fuel : Nat) (h : Heap) : Val → Heap
  | .obj id =>
      match fuel with
      | 0 => h
      | f + 1 =>
          match h.get id with
          | none => h
          | some e =>
              if e.rc ≤ 1 then
                let h' := h.remove id
                e.obj.children.foldl (fun acc c => acc.dropVal f c) h'
              else
                h.set id ⟨e.rc - 1, e.obj⟩
  | .agg _ _ fields =>
      match fuel with
      | 0 => h
      | f + 1 => fields.foldl (fun acc v => acc.dropVal f v) h
  | _ => h

def Heap.dropVals (fuel : Nat) (h : Heap) (vs : List Val) : Heap :=
  vs.foldl (fun acc v => acc.dropVal fuel v) h

/-- Defined language defects (structured `Cause.die` faults). -/
inductive DefectKind where
  | resumeTwice
  | arenaOwnerClosed
  | arenaClosed
  /-- A release of a buffer pool slot no lease holds. -/
  | leaseNotHeld
  | noMatch
  | divisionByZero
  | missingHandler
  | lazyCycle
  | custom (code : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Defined evaluator / machine faults (explicit non-stuck error stops). -/
inductive FaultKind where
  | outOfFuel
  | invalidLocal
  | invalidCode
  | typeError
  | reuseTokenEscape
  | aggregateReuseCandidate
  | leftoverLocals
  | globalCycle
  | missingLoopTarget
  | missingFunctionBoundary
  | deadlock
  | hostFault (code : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Failure cause, matching `Cause` in Flick's error model. -/
inductive Cause where
  | fail (payload : Val)
  | die (defect : DefectKind)
  | interrupt (byFiber : FiberId)
  | combined (left right : Cause)
  deriving Repr, BEq, Inhabited

/-- Terminal execution outcome. -/
inductive Outcome where
  | returned (v : Val)
  | raised (c : Cause)
  | fault (f : FaultKind)
  deriving Repr, BEq, Inhabited

/-- Multi-phase C0–C6 owner lifecycle (aligned with `MemoryScopes.lean`). -/
inductive OwnerPhase where
  | open_
  | closingHooks
  | closingChildren
  | finalizing
  | closed
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Registered scope finalizer entry. -/
structure FinalizerEntry where
  id : Nat
  fnVal : Val
  deriving Repr, BEq, Inhabited

/-- Observable finalizer execution event recorded in machine state. -/
structure FinalizerEvent where
  owner : OwnerId
  finId : Nat
  exit : ExitPath
  arenasLiveAtRun : Bool
  childrenEmptyAtRun : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Scoped arena owned by an `OwnerRecord`. -/
structure ArenaRecord where
  id : ArenaId
  slots : List Val
  retired : Bool
  /-- The block of an arena of `Arena.make_in`; close releases it. -/
  block : Option (ArenaBlock Val) := none
  deriving Repr, BEq, Inhabited

/-- Lexical scope/owner record tracking C0–C6 close state. -/
structure OwnerRecord where
  id : OwnerId
  phase : OwnerPhase
  hooks : List Nat
  children : List FiberId
  /-- Registration order (oldest first, newest last); C5 runs `finalizers.reverse`. -/
  finalizers : List FinalizerEntry
  arenas : List ArenaRecord
  deriving Repr, BEq, Inhabited

def OwnerRecord.mkOpen (id : OwnerId) : OwnerRecord :=
  { id, phase := .open_, hooks := [], children := [], finalizers := [], arenas := [] }

def OwnerRecord.allArenasLive (o : OwnerRecord) : Bool :=
  o.arenas.all (fun a => !a.retired)

def OwnerRecord.allArenasRetired (o : OwnerRecord) : Bool :=
  o.arenas.all ArenaRecord.retired

/-- Installed effect operation inside a handler activation. -/
structure InstalledOp where
  effect : Nat
  name : Nat
  cls : OpClass
  dicts : Nat
  arity : Nat
  fnVal : Val
  deriving Repr, BEq, Inhabited

/-- Active effect handler installed by `Operation::Handle`. -/
structure Activation where
  id : ActId
  ops : List InstalledOp
  retFn : Option Val
  errFn : Option Val
  owner : OwnerId
  deriving Repr, BEq, Inhabited

/-- Return/unwind boundary attached to each call frame. -/
inductive Dest where
  | top
  | bind (localId : Local)
  | bindMulti (locals : List Local)
  | initGlobal (name : Nat) (binding : Option Local)
  | handle (actId : ActId) (binding : Local)
  | discontinue (contId : ContId) (binding : Local)
  | catch_ (handler : Val) (binding : Local)
  | catchDefect (handler : Val) (binding : Local)
  | captureExit (binding : Local)
  | closeScope (oid prev : OwnerId) (binding : Option Local)
  | restoreOwner (prev : OwnerId) (binding : Local)
  | restoreEvidence (prevEv : Option OwnerId) (binding : Local)
  | loop_ (id : Nat) (code : CodeId) (savedArgs : List Val) (binding : Local)
  | fnBoundary (binding : Local)
  | genStrict (items : List Val) (binding : Local)
  | modifyCell (cid : CellId) (binding : Local)
  | layerRun (oid prev : OwnerId) (binding : Local)
  | lazyComplete (lid : LazyId) (binding : Local)
  deriving Repr, BEq, Inhabited

/-- Activation frame on a fiber's explicit call stack. -/
structure Frame where
  block : Block
  atIdx : Nat
  locals : List (Local × Val)
  vars : List VarId
  iters : List IterId
  dest : Dest
  evidence : Option OwnerId
  /-- Function and program counter of a bytecode frame. A memory IR frame
  leaves it unset and runs `block` from `atIdx`; a bytecode frame keys its
  `locals` by slot. -/
  pc : Option (CodeId × Nat) := none
  deriving Repr, BEq, Inhabited

/-- A fresh frame entering `fn`, the function `code` of `prog`, with `locals`
bound to its parameters. Bytecode programs start it at program counter `0`. -/
def Program.enterFrame (prog : Program) (code : CodeId) (fn : Function)
    (locals : List (Local × Val)) (dest : Dest) (evidence : Option OwnerId) : Frame :=
  { block := fn.body, atIdx := 0, locals, vars := [], iters := [], dest, evidence
    pc := if prog.bytecode then some (code, 0) else none }

def Frame.getLocal (f : Frame) (l : Local) : Option Val :=
  (f.locals.find? fun p => p.1 == l).map Prod.snd

def Frame.takeLocal (f : Frame) (l : Local) : Option (Val × Frame) :=
  match f.locals.find? (fun p => p.1 == l) with
  | none => none
  | some (_, v) =>
      let rec removeFirst : List (Local × Val) → List (Local × Val)
        | [] => []
        | (k, val) :: rest => if k == l then rest else (k, val) :: removeFirst rest
      some (v, { f with locals := removeFirst f.locals })

def Frame.setLocal (f : Frame) (l : Local) (v : Val) : Frame :=
  { f with locals := (l, v) :: f.locals }

/-- One-shot continuation state for `OpClass.control` handlers. -/
inductive ContState where
  | live (frames : List Frame) (owner : OwnerId) (binding : Local)
  | consumed
  | discontinued
  deriving Repr, BEq, Inhabited

/-- A root slot holds either a `Ref` value or the elements of a local array. -/
structure CellSlot where
  id : CellId
  val : Val
  elements : Option (List Val)
  deriving Repr, BEq, Inhabited

/-- Single-flight `Lazy` cell status. -/
inductive LazyStatus where
  | pending (taskVal : Val)
  | running
  | doneOk (val : Val)
  | doneFail (cause : Cause)
  deriving Repr, BEq, Inhabited

structure LazySlot where
  id : LazyId
  status : LazyStatus
  deriving Repr, BEq, Inhabited

/-- Frame-scoped mutable variable slot (`let mut`). -/
structure VarSlot where
  id : VarId
  val : Val
  deriving Repr, BEq, Inhabited

/-- Sequence iterator slot (`SeqOpen`/`SeqNext`). -/
structure IterSlot where
  id : IterId
  remaining : List Val
  deriving Repr, BEq, Inhabited

/-- Cooperative fiber execution status. -/
inductive FiberStatus where
  | runnable
  | running
  | parked (waitingOn : FiberId)
  | completed (val : Val)
  | failed (cause : Cause)
  deriving Repr, BEq, Inhabited

/-- Cooperative fiber record. -/
structure FiberState where
  id : FiberId
  status : FiberStatus
  frames : List Frame
  owner : OwnerId
  evidence : Option OwnerId
  interruptPending : Bool
  maskDepth : Nat
  deriving Repr, BEq, Inhabited

/-- Continuation action after discarding frames (abort/discontinue/loopExit/unwrapOption). -/
inductive DiscardResume where
  | deliverVal (binding : Local) (val : Val)
  | invokeControl (fnVal : Val) (args : List Val) (contId : ContId) (binding : Local)
  | invokeAbort (fnVal : Val) (args : List Val) (binding : Local)
  | loopContinue (id : Nat) (code : CodeId) (args : List Val) (binding : Local)
  | returnNone (binding : Local)
  | resumeUnwind (cause : Cause)
  deriving Repr, BEq, Inhabited

/-- Continuation action after a C0–C6 owner close finishes. A close met while
discarding resumes the discard with its remaining frames and original resume. -/
inductive CloseResume where
  | deliverVal (prevOwner : OwnerId) (binding : Option Local) (val : Val)
  | continueUnwind (prevOwner : OwnerId) (cause : Cause)
  | continueDiscard (prevOwner : OwnerId) (frames : List Frame) (exit : ExitPath)
      (resume : DiscardResume)
  deriving Repr, BEq, Inhabited

/-- Active operational mode of the memory machine. -/
inductive Mode where
  | running
  | unwinding (cause : Cause)
  | closing (oid : OwnerId) (exit : ExitPath) (pendingFins : List FinalizerEntry)
      (resume : CloseResume)
  | discarding (frames : List Frame) (exit : ExitPath) (resume : DiscardResume)
  | scheduling
  | halted (outcome : Outcome)
  deriving Repr, BEq, Inhabited

/-- Abstract host call request handed to the explicit host oracle relation. -/
structure HostReq where
  tag : Nat
  isForeign : Bool
  args : List Val
  deriving Repr, BEq, Inhabited

/-- Host oracle response. -/
inductive HostResp where
  | ok (v : Val)
  | fail (c : Cause)
  | fault (f : FaultKind)
  deriving Repr, BEq, Inhabited

/-- Opaque host world token threaded through oracle transitions. -/
abbrev HostWorld := Nat

/-- Explicit relational host oracle for `ForeignCall` and host primitives. -/
abbrev HostOracle := HostWorld → HostReq → HostResp → HostWorld → Prop

def HostOracle.Deterministic (oracle : HostOracle) : Prop :=
  ∀ w req r₁ w₁ r₂ w₂, oracle w req r₁ w₁ → oracle w req r₂ w₂ → r₁ = r₂ ∧ w₁ = w₂

def HostOracle.Total (oracle : HostOracle) : Prop :=
  ∀ w req, ∃ resp w', oracle w req resp w'

/-- Full memory machine configuration. -/
structure State where
  fuel : Nat
  mode : Mode
  heap : Heap
  globals : List (Nat × Option Val)
  cells : List CellSlot
  nextCell : CellId
  lazies : List LazySlot
  nextLazy : LazyId
  vars : List VarSlot
  nextVar : VarId
  iters : List IterSlot
  nextIter : IterId
  owners : List OwnerRecord
  nextOwner : OwnerId
  nextArena : ArenaId
  nextFin : Nat
  currentOwner : OwnerId
  currentEvidence : Option OwnerId
  frames : List Frame
  activations : List Activation
  nextAct : ActId
  continuations : List (ContId × ContState)
  nextCont : ContId
  activeFiber : FiberId
  fibers : List FiberState
  runQueue : List FiberId
  nextFiber : FiberId
  world : HostWorld
  finalizerLog : List FinalizerEvent
  deriving Repr, BEq, Inhabited

def State.isTerminal (s : State) : Prop :=
  ∃ out, s.mode = .halted out

def State.getOwner (s : State) (oid : OwnerId) : Option OwnerRecord :=
  s.owners.find? fun o => o.id == oid

def State.setOwner (s : State) (o : OwnerRecord) : State :=
  { s with owners := o :: s.owners.filter (fun x => x.id != o.id) }

def State.getAct (s : State) (aid : ActId) : Option Activation :=
  s.activations.find? fun a => a.id == aid

def State.removeAct (s : State) (aid : ActId) : State :=
  { s with activations := s.activations.filter (fun a => a.id != aid) }

def State.getCont (s : State) (cid : ContId) : Option ContState :=
  (s.continuations.find? fun p => p.1 == cid).map Prod.snd

def State.setCont (s : State) (cid : ContId) (st : ContState) : State :=
  { s with continuations := (cid, st) :: s.continuations.filter (fun p => p.1 != cid) }

def State.getCell (s : State) (cid : CellId) : Option CellSlot :=
  s.cells.find? fun c => c.id == cid && c.elements.isNone

def State.setCell (s : State) (c : CellSlot) : State :=
  { s with cells := c :: s.cells.filter (fun x => x.id != c.id) }

def State.getVar (s : State) (vid : VarId) : Option VarSlot :=
  s.vars.find? fun v => v.id == vid

def State.setVar (s : State) (v : VarSlot) : State :=
  { s with vars := v :: s.vars.filter (fun x => x.id != v.id) }

def State.getLazy (s : State) (lid : LazyId) : Option LazySlot :=
  s.lazies.find? fun l => l.id == lid

def State.setLazy (s : State) (l : LazySlot) : State :=
  { s with lazies := l :: s.lazies.filter (fun x => x.id != l.id) }

def State.getIter (s : State) (iid : IterId) : Option IterSlot :=
  s.iters.find? fun i => i.id == iid

def State.setIter (s : State) (i : IterSlot) : State :=
  { s with iters := i :: s.iters.filter (fun x => x.id != i.id) }

def State.getGlobal (s : State) (name : Nat) : Option (Option Val) :=
  (s.globals.find? fun p => p.1 == name).map Prod.snd

def State.setGlobal (s : State) (name : Nat) (v : Option Val) : State :=
  { s with globals := (name, v) :: s.globals.filter (fun p => p.1 != name) }

def State.halt (s : State) (out : Outcome) : State :=
  { s with mode := .halted out }

def State.enterUnwind (s : State) (cause : Cause) : State :=
  { s with mode := .unwinding cause }

/-- Structural well-formedness of active machine state against a validated `Program`. -/
structure StateWf (prog : Program) (s : State) : Prop where
  framesValid : ∀ f ∈ s.frames, ValidBlock prog f.block
  discardFramesValid : ∀ fs ex res, s.mode = .discarding fs ex res →
    ∀ f ∈ fs, ValidBlock prog f.block
  currentOwnerExists : ∃ o, s.getOwner s.currentOwner = some o

end Flick.MemoryMachine
