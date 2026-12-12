import Formal.Bytecode.Sim.Code

/-!
# The simulation relation

A memory machine state `s` and a bytecode machine state `b` are related when
they agree on everything but frames, and every frame of `b` is the bytecode
form of the frame of `s` at the same place: the same values in the same order,
keyed by slots instead of locals, positioned at the code that translates what
is left of the memory frame's block, with the same destination up to its
binding (a slot of the frame below instead of a local).

A frame below another awaits the binding of the destination above it; that
binding is in the translation's tokens but not yet in the frame's locals. The
relations below thread this awaited `(local, slot)` pair down every stack.
-/

namespace Flick.MemoryMachine

/-- The binding a destination delivers to. -/
def Dest.binding : Dest → Option Local
  | .top => none
  | .bind b => some b
  | .bindMulti _ => none
  | .initGlobal _ b => b
  | .handle _ b => some b
  | .discontinue _ b => some b
  | .catch_ _ b => some b
  | .catchDefect _ b => some b
  | .captureExit b => some b
  | .closeScope _ _ b => b
  | .restoreOwner _ b => some b
  | .restoreEvidence _ b => some b
  | .loop_ _ _ _ b => some b
  | .fnBoundary b => some b
  | .genStrict _ b => some b
  | .modifyCell _ b => some b
  | .layerRun _ _ b => some b
  | .lazyComplete _ b => some b

/-- The destination with its binding replaced by `b`. -/
def Dest.rebind : Dest → Option Nat → Dest
  | .top, _ => .top
  | .bind _, some b => .bind b
  | .bindMulti ds, _ => .bindMulti ds
  | .initGlobal n _, b => .initGlobal n b
  | .handle a _, some b => .handle a b
  | .discontinue c _, some b => .discontinue c b
  | .catch_ h _, some b => .catch_ h b
  | .catchDefect h _, some b => .catchDefect h b
  | .captureExit _, some b => .captureExit b
  | .closeScope o p _, b => .closeScope o p b
  | .restoreOwner p _, some b => .restoreOwner p b
  | .restoreEvidence e _, some b => .restoreEvidence e b
  | .loop_ i c a _, some b => .loop_ i c a b
  | .fnBoundary _, some b => .fnBoundary b
  | .genStrict i _, some b => .genStrict i b
  | .modifyCell c _, some b => .modifyCell c b
  | .layerRun o p _, some b => .layerRun o p b
  | .lazyComplete l _, some b => .lazyComplete l b
  | d, none => d

/-- The binding a discard delivers to once its frames are gone. -/
def DiscardResume.binding : DiscardResume → Option Local
  | .deliverVal b _ => some b
  | .invokeControl _ _ _ b => some b
  | .invokeAbort _ _ b => some b
  | .loopContinue _ _ _ b => some b
  | .returnNone b => some b
  | .resumeUnwind _ => none

def DiscardResume.rebind : DiscardResume → Nat → DiscardResume
  | .deliverVal _ v, b => .deliverVal b v
  | .invokeControl f a c _, b => .invokeControl f a c b
  | .invokeAbort f a _, b => .invokeAbort f a b
  | .loopContinue i c a _, b => .loopContinue i c a b
  | .returnNone _, b => .returnNone b
  | r, _ => r

end Flick.MemoryMachine

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Lists related pointwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

/-- The slots of `T` are distinct and below `next`. -/
def Fresh (T : Tokens) (next : Nat) : Prop :=
  (T.map Prod.snd).Nodup ∧ ∀ s ∈ T.map Prod.snd, s < next

/-- `d'` is `d` delivering to the slot of `aw` instead of its local. -/
def DestRel (d d' : Dest) (aw : Option (Local × Nat)) : Prop :=
  d.binding = aw.map Prod.fst ∧ d' = d.rebind (aw.map Prod.snd)

/-- The bytecode frame `g` is at the translation of what is left of `f`'s
block under tokens `T`, with the same variables, iterators and evidence. -/
def CodePart (p : Program) (bp : BProgram) (T : Tokens) (f g : Frame) : Prop :=
  g.vars = f.vars ∧ g.iters = f.iters ∧ g.evidence = f.evidence ∧
    ∃ c pc bf next site, g.pc = some (c, pc) ∧ bp.getFunction c = some bf ∧
      CodeAt p bf.code pc (f.block.instrs.drop f.atIdx) f.block.exit T next site ∧ Fresh T next

/-- `g` is the bytecode form of `f`, which awaits `aw` if it is set. -/
def FrameRel (p : Program) (bp : BProgram) (aw : Option (Local × Nat)) (f g : Frame) : Prop :=
  ∃ T, CodePart p bp (aw.toList ++ T) f g ∧ LocalsRel T f.locals g.locals

/-- Related stacks, the top frame awaiting `aw`. -/
def StackRel (p : Program) (bp : BProgram) : Option (Local × Nat) → List Frame → List Frame → Prop
  | _, [], [] => True
  | aw, f :: fs, g :: gs =>
      FrameRel p bp aw f g ∧ ∃ aw', DestRel f.dest g.dest aw' ∧ StackRel p bp aw' fs gs
  | _, _, _ => False

/-- Related frames of a discarded segment: only their values, variables,
iterators and destinations matter, so each frame may await anything. -/
def DiscardRel (p : Program) (bp : BProgram) (ds ds' : List Frame) : Prop :=
  All2 (fun f g => (∃ aw, FrameRel p bp aw f g) ∧ ∃ aw, DestRel f.dest g.dest aw) ds ds'

/-- `r'` is `r` delivering to the slot the remaining stack awaits. -/
def ResumeRel (p : Program) (bp : BProgram) (frames frames' : List Frame)
    (r r' : DiscardResume) : Prop :=
  match r.binding with
  | some x => ∃ d, r' = r.rebind d ∧ StackRel p bp (some (x, d)) frames frames'
  | none => r' = r ∧ ∃ aw, StackRel p bp aw frames frames'

def CloseRel (p : Program) (bp : BProgram) (frames frames' : List Frame) :
    CloseResume → CloseResume → Prop
  | .deliverVal prev b v, .deliverVal prev' b' v' =>
      prev = prev' ∧ v = v' ∧ ∃ aw, b = aw.map Prod.fst ∧ b' = aw.map Prod.snd ∧
        StackRel p bp aw frames frames'
  | .continueUnwind prev c, .continueUnwind prev' c' =>
      prev = prev' ∧ c = c' ∧ ∃ aw, StackRel p bp aw frames frames'
  | .continueDiscard prev ds e r, .continueDiscard prev' ds' e' r' =>
      prev = prev' ∧ e = e' ∧ DiscardRel p bp ds ds' ∧ ResumeRel p bp frames frames' r r'
  | _, _ => False

def ModeRel (p : Program) (bp : BProgram) (frames frames' : List Frame) : Mode → Mode → Prop
  | .running, .running => StackRel p bp none frames frames'
  | .unwinding c, .unwinding c' => c = c' ∧ ∃ aw, StackRel p bp aw frames frames'
  | .closing o e fs r, .closing o' e' fs' r' =>
      o = o' ∧ e = e' ∧ fs = fs' ∧ CloseRel p bp frames frames' r r'
  | .discarding ds e r, .discarding ds' e' r' =>
      e = e' ∧ DiscardRel p bp ds ds' ∧ ResumeRel p bp frames frames' r r'
  | .scheduling, .scheduling => ∃ aw, StackRel p bp aw frames frames'
  | .halted o, .halted o' => o = o'
  | _, _ => False

def ContRel (p : Program) (bp : BProgram) : ContState → ContState → Prop
  | .live fs o x, .live fs' o' d =>
      -- A captured segment ends at the frame of its handler.
      o = o' ∧ StackRel p bp (some (x, d)) fs fs' ∧
        ∃ act hb, fs.getLast?.map Frame.dest = some (.handle act hb)
  | .consumed, .consumed => True
  | .discontinued, .discontinued => True
  | _, _ => False

def ContsRel (p : Program) (bp : BProgram) (cs cs' : List (ContId × ContState)) : Prop :=
  All2 (fun a b => a.1 = b.1 ∧ ContRel p bp a.2 b.2) cs cs'

def FiberRel (p : Program) (bp : BProgram) (fb fb' : FiberState) : Prop :=
  fb' = { fb with frames := fb'.frames } ∧ StackRel p bp none fb.frames fb'.frames

def FibersRel (p : Program) (bp : BProgram) (fs fs' : List FiberState) : Prop :=
  All2 (FiberRel p bp) fs fs'

/-- A state without its frame-holding parts. -/
def _root_.Flick.MemoryMachine.State.core (s : State) : State :=
  { s with frames := [], mode := .running, continuations := [], fibers := [] }

/-- `b` agrees with `s` outside frames, and their frame-holding parts are related. -/
def StateRel (p : Program) (bp : BProgram) (s b : State) : Prop :=
  b.core = s.core ∧ ModeRel p bp s.frames b.frames s.mode b.mode ∧
    ContsRel p bp s.continuations b.continuations ∧ FibersRel p bp s.fibers b.fibers

/-- Related step results: the same kind of step to related states, the same
host request with related continuations, or both stuck. Rule names may
differ, as one instruction may stand for two memory operations. -/
def ActRel (p : Program) (bp : BProgram) : StepAction → StepAction → Prop
  | .pure _ s, .pure _ b => StateRel p bp s b
  | .host _ req k, .host _ req' k' => req = req' ∧ ∀ resp w, StateRel p bp (k resp w) (k' resp w)
  | .stuck, .stuck => True
  | _, _ => False

end Flick.Bytecode
