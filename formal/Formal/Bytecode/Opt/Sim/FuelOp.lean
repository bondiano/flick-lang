import Formal.Bytecode.Opt.Sim.FuelBase

/-!
# Fuel-Invariance of `stepOp` (#981)

Proves `stepOp_fuel` across all `MemOp` constructors.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem stepPerform_fuel (prog : Program) (s : State) (f : Nat) (fr : Frame)
    (rest : List Frame) (b : Local) (eff opN : Nat) (ds args : List Local) :
    stepPerform prog { s with fuel := f } fr rest b eff opN ds args =
      actionWithFuel f (stepPerform prog s fr rest b eff opN ds args) := by
  have hfind_mk : ∀ (m : Mode) (hp : Heap) (gl : List (Nat × Option Val)) (cs : List CellSlot)
      (nc : CellId) (lz : List LazySlot) (nl : LazyId) (vr : List VarSlot) (nv : VarId)
      (it : List IterSlot) (ni : IterId) (ow : List OwnerRecord) (no : OwnerId)
      (na : ArenaId) (nf : Nat) (co : OwnerId) (ce : Option OwnerId) (frs : List Frame)
      (ac : List Activation) (nac : ActId) (ct : List (ContId × ContState)) (nct : ContId)
      (af : FiberId) (fb : List FiberState) (rq : List FiberId) (nfb : FiberId)
      (wl : HostWorld) (fl : List FinalizerEvent) (f₀ : Nat) (acc fs : List Frame),
      findHandlerFrame
        (State.mk f m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
        eff opN acc fs =
      findHandlerFrame
        (State.mk f₀ m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl)
        eff opN acc fs := by
    intro m hp gl cs nc lz nl vr nv it ni ow no na nf co ce frs ac nac ct nct af fb rq nfb wl fl f₀ acc fs
    induction fs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
        simp only [findHandlerFrame]
        cases g.dest with
        | handle aid _ =>
            dsimp only [State.getAct]
            cases ac.find? (fun a => a.id == aid) with
            | none => exact ih _
            | some a =>
                dsimp only
                cases a.ops.find? (fun o => o.effect == eff && o.name == opN) with
                | none => exact ih _
                | some _ => rfl
        | _ => exact ih _
  cases s; dsimp only [stepPerform, State.halt, State.enterUnwind, actionWithFuel]
  cases takeLocals fr (ds ++ args) with
  | none => rfl
  | some p =>
      rcases p with ⟨vals, f1⟩
      dsimp only
      rw [hfind_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]
      cases findHandlerFrame _ eff opN [] (f1 :: rest) with
      | none => rfl
      | some res =>
          rcases res with ⟨_, _, _, _, iop⟩
          dsimp only [State.removeAct, State.setCont, actionWithFuel]
          cases iop.cls with
          | abort => rfl
          | tail =>
              exact congrArg (StepAction.pure _) (congrArg Prod.snd
                (app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _))
          | control =>
              exact congrArg (StepAction.pure _) (congrArg Prod.snd
                (app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _))

theorem stepOp_fuel (prog : Program) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (dst : Local) (op : MemOp) :
    stepOp prog { s with fuel := f } fr rest dst op =
      actionWithFuel f (stepOp prog s fr rest dst op) := by
  have hbase : ({ { s with fuel := f } with frames := fr :: rest } : State) =
      { { s with frames := fr :: rest } with fuel := f } := by cases s; rfl
  cases op with
  | construct tag fs rep lay =>
      dsimp only [stepOp]; rw [hbase]; exact stepConstruct_fuel _ f fr rest dst _ tag fs [] rep lay
  | constructWithDicts tag fs ds rep lay =>
      dsimp only [stepOp]; rw [hbase]; exact stepConstruct_fuel _ f fr rest dst _ tag fs ds rep lay
  | project obj fld _ =>
      dsimp only [stepOp]; rw [hbase]; exact stepProject_fuel _ f fr rest dst obj fld
  | field obj lbl | fieldSlot obj lbl _ =>
      dsimp only [stepOp]; rw [hbase]; exact stepField_fuel _ f fr rest dst obj lbl
  | update obj flds =>
      dsimp only [stepOp]; rw [hbase]; exact stepUpdate_fuel _ f fr rest dst obj flds
  | dropReuse obj =>
      dsimp only [stepOp]; rw [hbase]; exact stepDropReuse_fuel _ f fr rest dst obj
  | reuse obj tag fs rep lay =>
      dsimp only [stepOp]; rw [hbase]; exact stepReuseTagged_fuel _ f fr rest dst _ obj tag fs [] rep lay
  | reuseWithDicts obj tag fs ds rep lay =>
      dsimp only [stepOp]; rw [hbase]; exact stepReuseTagged_fuel _ f fr rest dst _ obj tag fs ds rep lay
  | reuseRecord obj flds =>
      dsimp only [stepOp]; rw [hbase]; exact stepReuseRecord_fuel _ f fr rest dst obj flds
  | unboxConsume obj =>
      dsimp only [stepOp]; rw [hbase]; exact stepUnboxConsume_fuel _ f fr rest dst obj
  | handle body effs ret errs =>
      dsimp only [stepOp]; rw [hbase]; exact stepHandle_fuel prog _ f fr rest dst body effs ret errs
  | perform eff opN ds args =>
      dsimp only [stepOp]; rw [hbase]; exact stepPerform_fuel prog _ f fr rest dst eff opN ds args
  | intrinsic kind args =>
      dsimp only [stepOp]; rw [hbase]
      cases takeLocals fr args with
      | none => cases s; rfl
      | some p => exact stepIntrinsic_fuel prog _ f p.2 rest dst kind p.1
  | await_ taskLocal =>
      cases s; dsimp only [stepOp, State.halt, actionWithFuel]
      cases fr.takeLocal taskLocal with
      | none => rfl
      | some _ =>
          dsimp only [actionWithFuel]
          rw [await_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _]
  | apply fn arg =>
      cases s; dsimp only [stepOp, State.halt, actionWithFuel]
      cases takeLocals fr [fn, arg] with
      | none => rfl
      | some p =>
          rcases p with ⟨vs, _⟩
          cases vs with
          | nil => rfl
          | cons _ vs1 =>
              cases vs1 with
              | nil => rfl
              | cons _ vs2 =>
                  cases vs2 with
                  | cons _ _ => rfl
                  | nil =>
                      dsimp only [actionWithFuel]
                      rw [app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _]
  | method dict label =>
      cases s; dsimp only [stepOp, State.halt, storeTop, actionWithFuel]
      cases fr.getLocal dict with
      | none => rfl
      | some dv =>
          cases dv with
          | obj id =>
              dsimp only
              cases ‹Heap›.get id with
              | none => rfl
              | some e =>
                  rcases e with ⟨_, obj⟩
                  cases obj with
                  | dict es =>
                      dsimp only
                      cases es.find? (fun x => x.1 == label) with
                      | none => rfl
                      | some ent =>
                          rcases ent with ⟨_, isG, _⟩
                          cases isG with
                          | false => rfl
                          | true =>
                              dsimp only [actionWithFuel]
                              exact congrArg (StepAction.pure _) (congrArg Prod.snd
                                (app_mk prog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _))
                  | _ => rfl
          | _ => rfl
  | call code args | loop_ _ code args | functionBoundary code args | generateStrict code args =>
      cases s; dsimp only [stepOp, State.halt, actionWithFuel]
      cases takeLocals fr args with
      | none => rfl
      | some p =>
          dsimp only [actionWithFuel]; unfold pushCallFrame
          cases prog.getFunction code with
          | none => rfl
          | some fn =>
              dsimp only [actionWithFuel]
              cases (fn.params.length != p.1.length) <;> rfl
  | within ownerL code args | withOwnerEvidence ownerL code args =>
      cases s; dsimp only [stepOp, State.halt, actionWithFuel]
      cases takeLocals fr (ownerL :: args) with
      | none => rfl
      | some p =>
          rcases p with ⟨allVs, _⟩
          cases allVs with
          | nil => rfl
          | cons hd vs =>
              cases hd <;> dsimp only [State.halt, actionWithFuel] <;> (try rfl) <;> (
                unfold pushCallFrame
                cases prog.getFunction code with
                | none => rfl
                | some fn =>
                    dsimp only [actionWithFuel]
                    cases (fn.params.length != vs.length) <;> rfl)
  | global name =>
      cases s; dsimp only [stepOp, State.getGlobal, State.setGlobal, State.halt, storeTop, actionWithFuel]
      cases (‹List (Nat × Option Val)›.find? fun p => p.1 == name).map Prod.snd with
      | some cachedOpt => cases cachedOpt <;> rfl
      | none =>
          dsimp only [actionWithFuel]
          cases prog.getGlobal name with
          | none => rfl
          | some code =>
              dsimp only [actionWithFuel]; unfold pushCallFrame
              cases prog.getFunction code with
              | none => rfl
              | some fn =>
                  dsimp only [actionWithFuel]
                  cases (fn.params.length != ([] : List Val).length) <;> rfl
  | foreignCall _ _ =>
      cases s; dsimp only [stepOp, State.halt, actionWithFuel]
      cases takeLocals fr _ with
      | none => rfl
      | some _ =>
          apply congrArg (StepAction.host _ _)
          funext resp w; unfold applyHostResp; split <;> rfl
  | literal _ | record _ | match_ _ _ _ | closure _ _ | task _ _ | readOwnerEvidence
  | binary _ _ _ | not_ _ | neg _ _ | boxAggregate _ _ | unboxBorrow _ | serviceTag _
  | dictionary _ | structure_ _ _ | recoveryResult _ | varMake _ | varGet _ | varSet _ _
  | loopExit _ _ | unwrapOption _ | generateLazy _ _ _ _ | yield_ _ | seqOpen _
  | seqNext _ | label _ =>
      cases s; dsimp only [stepOp, State.getVar, State.setVar, State.getIter, State.setIter,
        State.halt, State.enterUnwind, storeTop, actionWithFuel]
      repeat' (first | rfl | split)

end Flick.Bytecode
