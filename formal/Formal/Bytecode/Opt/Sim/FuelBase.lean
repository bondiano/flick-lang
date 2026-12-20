import Formal.Bytecode.Opt.Sim.Rel

/-!
# Fuel-Erased Step Definitions and Base Fuel-Invariance Helpers (#981)

Defines `stepNoFuel`, `stepByteNoFuel`, `actionWithFuel`, and fuel-independence
lemmas for frame entry, closure/task/return dispatch, intrinsics, and data/reuse
helpers.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

def stepNoFuel (prog : Program) (running : State → StepAction) (s : State) : StepAction :=
  match s.mode with
  | .halted _ => .stuck
  | .running => running s
  | .unwinding cause =>
      let (r, s') := stepUnwinding prog s cause
      .pure r s'
  | .closing oid exit pending resume =>
      let (r, s') := stepClosing s oid exit pending resume
      .pure r s'
  | .discarding frames exit resume =>
      let (r, s') := stepDiscarding prog s frames exit resume
      .pure r s'
  | .scheduling =>
      let (r, s') := stepScheduling s
      .pure r s'

def stepByteNoFuel (bp : BProgram) (s : State) : StepAction :=
  stepNoFuel bp.shell (stepCode bp) s

def actionWithFuel (f : Nat) : StepAction → StepAction
  | .stuck => .stuck
  | .pure r s' => .pure r { s' with fuel := f }
  | .host r req k => .host r req (fun resp w => { k resp w with fuel := f })

theorem stepByte_succ (bp : BProgram) (s : State) (f : Nat) :
    stepByte bp { s with fuel := f + 1 } = stepByteNoFuel bp { s with fuel := f } := by
  cases s.mode <;> simp [stepByte, stepWith, stepByteNoFuel, stepNoFuel]

theorem state_fuel_self (s : State) : { s with fuel := s.fuel } = s := by
  cases s; rfl

theorem state_fuel_idem (s : State) (f₁ f₂ : Nat) :
    { { s with fuel := f₁ } with fuel := f₂ } = { s with fuel := f₂ } := by
  cases s; rfl

theorem deliverToFrame_fuel (s : State) (f : Nat) (b : Option Local) (v : Val) :
    deliverToFrame { s with fuel := f } b v = { deliverToFrame s b v with fuel := f } := by
  cases s; unfold deliverToFrame; cases b <;> cases ‹List Frame› <;> rfl

theorem pushCallFrame_fuel (prog : Program) (s : State) (f : Nat)
    (code : CodeId) (args : List Val) (dest : Dest) :
    pushCallFrame prog { s with fuel := f } code args dest =
      (pushCallFrame prog s code args dest).map (fun s' => { s' with fuel := f }) := by
  cases s; unfold pushCallFrame
  cases prog.getFunction code with
  | none => rfl
  | some fn => dsimp only; split <;> rfl

theorem push_mk (prog : Program) (m : Mode) (hp : Heap) (gl : List (Nat × Option Val))
    (cs : List CellSlot) (nc : CellId) (lz : List LazySlot) (nl : LazyId) (vr : List VarSlot)
    (nv : VarId) (it : List IterSlot) (ni : IterId) (ow : List OwnerRecord) (no : OwnerId)
    (na : ArenaId) (nf : Nat) (co : OwnerId) (ce : Option OwnerId) (frs : List Frame)
    (ac : List Activation) (nac : ActId) (ct : List (ContId × ContState)) (nct : ContId)
    (af : FiberId) (fb : List FiberState) (rq : List FiberId) (nfb : FiberId)
    (wl : HostWorld) (fl : List FinalizerEvent) (f f₀ : Nat)
    (code : CodeId) (args : List Val) (d : Dest) :
    pushCallFrame prog
      (State.mk f m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      code args d =
    (pushCallFrame prog
      (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      code args d).map (fun s' => { s' with fuel := f }) :=
  pushCallFrame_fuel prog
    (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
    f code args d

theorem applyClosureVal_fuel (prog : Program) (s : State) (f : Nat)
    (fnVal argVal : Val) (dest : Dest) :
    applyClosureVal prog { s with fuel := f } fnVal argVal dest =
      let p := applyClosureVal prog s fnVal argVal dest
      (p.1, { p.2 with fuel := f }) := by
  cases s; unfold applyClosureVal
  cases fnVal with
  | cont cid =>
      dsimp only [State.getCont, State.setCont, State.halt, State.enterUnwind]
      repeat' (first | rfl | split)
  | obj cid =>
      dsimp only [State.halt]
      cases ‹Heap›.get cid with
      | none => rfl
      | some e =>
          rcases e with ⟨_, obj⟩
          cases obj with
          | closure code _ =>
              dsimp only; unfold pushCallFrame
              cases prog.getFunction code with
              | none => rfl
              | some fn =>
                  dsimp only
                  cases (fn.params.length != [Val.obj cid, argVal].length) <;> rfl
          | _ => rfl
  | _ => rfl

theorem app_mk (prog : Program) (m : Mode) (hp : Heap) (gl : List (Nat × Option Val))
    (cs : List CellSlot) (nc : CellId) (lz : List LazySlot) (nl : LazyId) (vr : List VarSlot)
    (nv : VarId) (it : List IterSlot) (ni : IterId) (ow : List OwnerRecord) (no : OwnerId)
    (na : ArenaId) (nf : Nat) (co : OwnerId) (ce : Option OwnerId) (frs : List Frame)
    (ac : List Activation) (nac : ActId) (ct : List (ContId × ContState)) (nct : ContId)
    (af : FiberId) (fb : List FiberState) (rq : List FiberId) (nfb : FiberId)
    (wl : HostWorld) (fl : List FinalizerEvent) (f f₀ : Nat)
    (fnVal argVal : Val) (d : Dest) :
    applyClosureVal prog
      (State.mk f m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      fnVal argVal d =
    let p := applyClosureVal prog
      (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      fnVal argVal d
    (p.1, { p.2 with fuel := f }) :=
  applyClosureVal_fuel prog
    (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
    f fnVal argVal d

theorem awaitTaskVal_fuel (prog : Program) (s : State) (f : Nat)
    (tVal : Val) (dest : Dest) :
    awaitTaskVal prog { s with fuel := f } tVal dest =
      let p := awaitTaskVal prog s tVal dest
      (p.1, { p.2 with fuel := f }) := by
  cases s; unfold awaitTaskVal
  cases tVal with
  | obj cid =>
      dsimp only [State.halt]
      cases ‹Heap›.get cid with
      | none => rfl
      | some e =>
          rcases e with ⟨_, obj⟩
          cases obj with
          | task code _ =>
              dsimp only; unfold pushCallFrame
              cases prog.getFunction code with
              | none => rfl
              | some fn =>
                  dsimp only
                  cases (fn.params.length != [Val.obj cid, .unit].length) <;> rfl
          | _ => rfl
  | _ => rfl

theorem await_mk (prog : Program) (m : Mode) (hp : Heap) (gl : List (Nat × Option Val))
    (cs : List CellSlot) (nc : CellId) (lz : List LazySlot) (nl : LazyId) (vr : List VarSlot)
    (nv : VarId) (it : List IterSlot) (ni : IterId) (ow : List OwnerRecord) (no : OwnerId)
    (na : ArenaId) (nf : Nat) (co : OwnerId) (ce : Option OwnerId) (frs : List Frame)
    (ac : List Activation) (nac : ActId) (ct : List (ContId × ContState)) (nct : ContId)
    (af : FiberId) (fb : List FiberState) (rq : List FiberId) (nfb : FiberId)
    (wl : HostWorld) (fl : List FinalizerEvent) (f f₀ : Nat)
    (tv : Val) (d : Dest) :
    awaitTaskVal prog
      (State.mk f m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      tv d =
    let p := awaitTaskVal prog
      (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      tv d
    (p.1, { p.2 with fuel := f }) :=
  awaitTaskVal_fuel prog
    (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
    f tv d

theorem stepReturn_fuel (prog : Program) (s : State) (f : Nat) (dest : Dest) (val : Val) :
    stepReturn prog { s with fuel := f } dest val =
      let p := stepReturn prog s dest val
      (p.1, { p.2 with fuel := f }) := by
  cases s
  cases dest with
  | handle actId b =>
      dsimp only [stepReturn, State.getAct, State.removeAct, deliverToFrame]
      cases ‹List Activation›.find? (fun a => a.id == actId) with
      | none => dsimp only; repeat' (first | rfl | split)
      | some act =>
          dsimp only
          cases act.retFn with
          | none => dsimp only; repeat' (first | rfl | split)
          | some retFn =>
              dsimp only
              rw [app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ retFn val (.bind b)]
  | loop_ id code savedArgs b =>
      dsimp only [stepReturn, State.halt]
      unfold pushCallFrame
      cases prog.getFunction code with
      | none => rfl
      | some fn =>
          dsimp only
          cases (fn.params.length != savedArgs.length) <;> rfl
  | _ =>
      dsimp only [stepReturn, deliverToFrame, beginCloseOwner,
        State.setGlobal, State.getCont, State.setCont, State.getCell, State.setCell,
        State.setLazy, State.halt]
      repeat' (first | rfl | split)

theorem ret_mk (prog : Program) (m : Mode) (hp : Heap) (gl : List (Nat × Option Val))
    (cs : List CellSlot) (nc : CellId) (lz : List LazySlot) (nl : LazyId) (vr : List VarSlot)
    (nv : VarId) (it : List IterSlot) (ni : IterId) (ow : List OwnerRecord) (no : OwnerId)
    (na : ArenaId) (nf : Nat) (co : OwnerId) (ce : Option OwnerId) (frs : List Frame)
    (ac : List Activation) (nac : ActId) (ct : List (ContId × ContState)) (nct : ContId)
    (af : FiberId) (fb : List FiberState) (rq : List FiberId) (nfb : FiberId)
    (wl : HostWorld) (fl : List FinalizerEvent) (f f₀ : Nat)
    (d : Dest) (val : Val) :
    stepReturn prog
      (State.mk f m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      d val =
    let p := stepReturn prog
      (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
      d val
    (p.1, { p.2 with fuel := f }) :=
  stepReturn_fuel prog
    (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
    f d val

theorem stepArena_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame) (dst : Local)
    (op : ArenaOp) (vs : List Val) :
    stepArena { s with fuel := f } fr rest dst op vs =
      actionWithFuel f (stepArena s fr rest dst op vs) := by
  cases s; dsimp only [stepArena, arenaNext, withBuffer, withBlock, storeTagged, arenaFault,
    arenaClosed, State.liveArena, State.setArena, State.getOwner, State.setOwner, State.halt,
    State.enterUnwind, storeTop, actionWithFuel]
  repeat' (first
    | rfl
    | (apply congrArg (StepAction.host _ _); funext resp w; unfold applyHostResp; split <;> rfl)
    | split)

theorem stepIntrinsic_fuel (prog : Program) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (dst : Local) (kind : IntrinsicKind) (vs : List Val) :
    stepIntrinsic prog { s with fuel := f } fr rest dst kind vs =
      actionWithFuel f (stepIntrinsic prog s fr rest dst kind vs) := by
  cases kind
  case arena op => exact stepArena_fuel { s with frames := fr :: rest } f fr rest dst op vs
  all_goals (
    cases s; dsimp only [stepIntrinsic, faultDrop, State.getOwner, State.setOwner, State.getAct,
      State.removeAct, State.getCont, State.setCont, State.getCell, State.setCell, State.getVar,
      State.setVar, State.getLazy, State.setLazy, State.getIter, State.setIter, State.getGlobal,
      State.setGlobal, State.halt, State.enterUnwind, storeTop, actionWithFuel]
    repeat' (first
      | rfl
      | exact congrArg (StepAction.pure _) (congrArg Prod.snd
          (app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _))
      | exact congrArg (StepAction.pure _) (congrArg Prod.snd
          (await_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _))
      | (apply congrArg (StepAction.host _ _); funext resp w; unfold applyHostResp; split <;> rfl)
      | split))

theorem stepConstruct_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b : Local) (r : RuleName) (tag : Nat) (fs ds : List Local) (rep : ValueRep)
    (lay : Option CellLayout) :
    stepConstruct { s with fuel := f } fr rest b r tag fs ds rep lay =
      actionWithFuel f (stepConstruct s fr rest b r tag fs ds rep lay) := by
  cases s; unfold stepConstruct; cases takeLocals fr (fs ++ ds) with
  | none => rfl
  | some p => cases rep <;> rfl

theorem stepProject_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) (fld : Nat) :
    stepProject { s with fuel := f } fr rest b obj fld =
      actionWithFuel f (stepProject s fr rest b obj fld) := by
  cases s; dsimp only [stepProject, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepField_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) (lbl : Nat) :
    stepField { s with fuel := f } fr rest b obj lbl =
      actionWithFuel f (stepField s fr rest b obj lbl) := by
  cases s; dsimp only [stepField, State.halt, storeTop, actionWithFuel]
  repeat' (first
    | rfl
    | (apply congrArg (StepAction.host _ _); funext resp w; unfold applyHostResp; split <;> rfl)
    | split)

theorem stepUpdate_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) (flds : List (Nat × Local)) :
    stepUpdate { s with fuel := f } fr rest b obj flds =
      actionWithFuel f (stepUpdate s fr rest b obj flds) := by
  cases s; dsimp only [stepUpdate, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepDropReuse_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) :
    stepDropReuse { s with fuel := f } fr rest b obj =
      actionWithFuel f (stepDropReuse s fr rest b obj) := by
  cases s; dsimp only [stepDropReuse, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepReuseTagged_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b : Local) (r : RuleName) (obj : Local) (tag : Nat) (fs ds : List Local)
    (rep : ValueRep) (lay : Option CellLayout) :
    stepReuseTagged { s with fuel := f } fr rest b r obj tag fs ds rep lay =
      actionWithFuel f (stepReuseTagged s fr rest b r obj tag fs ds rep lay) := by
  cases s; dsimp only [stepReuseTagged, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepReuseRecord_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) (flds : List (Nat × Local)) :
    stepReuseRecord { s with fuel := f } fr rest b obj flds =
      actionWithFuel f (stepReuseRecord s fr rest b obj flds) := by
  cases s; dsimp only [stepReuseRecord, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepUnboxConsume_fuel (s : State) (f : Nat) (fr : Frame) (rest : List Frame)
    (b obj : Local) :
    stepUnboxConsume { s with fuel := f } fr rest b obj =
      actionWithFuel f (stepUnboxConsume s fr rest b obj) := by
  cases s; dsimp only [stepUnboxConsume, State.halt, storeTop, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepHandle_fuel (prog : Program) (s : State) (f : Nat) (fr : Frame)
    (rest : List Frame) (b body : Local) (effs : List HandlerEffect)
    (ret errs : Option Local) :
    stepHandle prog { s with fuel := f } fr rest b body effs ret errs =
      actionWithFuel f (stepHandle prog s fr rest b body effs ret errs) := by
  cases s; dsimp only [stepHandle, State.halt, actionWithFuel]
  cases takeLocals fr _ with
  | none => rfl
  | some p =>
      rcases p with ⟨vs, _⟩
      cases vs with
      | nil => rfl
      | cons bodyVal _ =>
          dsimp only [actionWithFuel]
          exact congrArg (StepAction.pure _) (congrArg Prod.snd
            (app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ bodyVal .unit _))

end Flick.Bytecode
