import Formal.Bytecode.Opt.Sim.FuelOp

/-!
# Fuel-Invariance of `stepFused`, `stepInstr`, and `stepByteNoFuel` (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem stepFused_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (i : BInstr) :
    stepFused bp { s with fuel := f } fr rest i =
      actionWithFuel f (stepFused bp s fr rest i) := by
  cases i with
  | tailCall dst code args =>
      dsimp only [stepFused]
      cases takeLocals fr args with
      | none => cases s; rfl
      | some p =>
          dsimp only
          split
          · cases s; dsimp only [actionWithFuel]; unfold pushCallFrame
            cases bp.shell.getFunction code with
            | none => rfl
            | some fn =>
                dsimp only [actionWithFuel]
                cases (fn.params.length != p.1.length) <;> rfl
          · exact stepOp_fuel bp.shell s f fr rest dst (.call code args)
  | tailApply dst fn arg =>
      dsimp only [stepFused]
      cases takeLocals fr [fn, arg] with
      | none => cases s; rfl
      | some p =>
          rcases p with ⟨vs, _⟩
          cases vs with
          | nil => cases s; rfl
          | cons _ vs1 =>
              cases vs1 with
              | nil => cases s; rfl
              | cons _ vs2 =>
                  cases vs2 with
                  | cons _ _ => cases s; rfl
                  | nil =>
                      dsimp only; split
                      · cases s; dsimp only [actionWithFuel]
                        exact congrArg (StepAction.pure _) (congrArg Prod.snd
                          (app_mk bp.shell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _))
                      · exact stepOp_fuel bp.shell s f fr rest dst (.apply fn arg)
  | retUnit =>
      dsimp only [stepFused]; unfold returnFrom; cases s
      dsimp only [releaseFrameResources, State.getVar, State.getIter, State.halt, actionWithFuel]
      repeat' (first
        | rfl
        | (dsimp only [actionWithFuel];
           rw [ret_mk bp.shell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _])
        | split)
  | _ =>
      have hcs : ∀ l r, computeSources { s with fuel := f } fr l r = computeSources s fr l r := by
        intro l r; cases s; rfl
      have hmf : ∀ o, matchFlagVal { s with fuel := f } fr o = matchFlagVal s fr o := by
        intro o; cases s; rfl
      dsimp only [stepFused, stepOpt] <;> (try rfl)
      all_goals (
        try rw [hcs]
        try rw [hmf]
        cases s
        dsimp only [branchOn, setVarTo, State.getVar, State.setVar, State.getGlobal,
          State.halt, storeTop, actionWithFuel]
        repeat' (first
          | rfl
          | (split; try dsimp only [branchOn, setVarTo, State.getVar, State.setVar,
               State.getGlobal, State.halt, storeTop, actionWithFuel])))

theorem stepInstr_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr bp { s with fuel := f } fr rest i =
      actionWithFuel f (stepInstr bp s fr rest i) := by
  cases i <;> dsimp only [stepInstr]
  all_goals (try exact stepOp_fuel bp.shell s f fr rest _ _)
  all_goals (try exact stepFused_fuel bp s f fr rest _)
  · -- dup
    cases s; dsimp only [State.halt, storeTop, actionWithFuel]; repeat' (first | rfl | split)
  · -- drop
    cases s; dsimp only [State.halt, actionWithFuel]; repeat' (first | rfl | split)
  · -- ret
    cases fr.takeLocal _ with
    | none => cases s; rfl
    | some _ =>
        unfold returnFrom; cases s
        dsimp only [releaseFrameResources, State.getVar, State.getIter, State.halt, actionWithFuel]
        repeat' (first
          | rfl
          | (dsimp only [actionWithFuel];
             rw [ret_mk bp.shell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _])
          | split)
  · -- branch
    cases s; unfold branchOn; dsimp only [State.halt, actionWithFuel]
    repeat' (first | rfl | split)

theorem stepByteNoFuel_fuel (bp : BProgram) (s : State) (f : Nat) :
    stepByteNoFuel bp { s with fuel := f } =
      actionWithFuel f (stepByteNoFuel bp { s with fuel := 0 }) := by
  have hgen : ∀ x : State, stepByteNoFuel bp { x with fuel := f } =
      actionWithFuel f (stepByteNoFuel bp x) := by
    intro x
    unfold stepByteNoFuel stepNoFuel
    cases hm : x.mode with
    | halted _ => rfl
    | scheduling =>
        cases x; dsimp only [actionWithFuel] at hm ⊢; subst hm
        unfold stepScheduling
        dsimp only [State.halt, actionWithFuel]
        repeat' (first | rfl | split)
    | closing _ _ _ _ =>
        cases x; dsimp only [actionWithFuel] at hm ⊢; subst hm
        unfold stepClosing finishCloseResume deliverToFrame
        dsimp only [State.getOwner, State.setOwner, actionWithFuel]
        repeat' (first | rfl | split)
    | unwinding _ =>
        cases x; dsimp only [actionWithFuel] at hm ⊢; subst hm
        unfold stepUnwinding releaseFrameResources unwindInto deliverToFrame beginCloseOwner
        dsimp only [State.getVar, State.getIter, State.getAct, State.removeAct, State.getCont,
          State.setCont, State.setGlobal, State.setLazy, State.halt, State.enterUnwind,
          actionWithFuel]
        repeat' (first | rfl | split)
    | discarding frames _ resume =>
        cases x; dsimp only [actionWithFuel] at hm ⊢; subst hm
        cases frames with
        | nil =>
            cases resume with
            | loopContinue _ code args _ =>
                dsimp only [stepDiscarding, discardDone, State.halt, actionWithFuel]
                unfold pushCallFrame
                cases bp.shell.getFunction code with
                | none => rfl
                | some fn =>
                    dsimp only [State.halt, actionWithFuel]
                    cases (fn.params.length != args.length) <;> rfl
            | _ =>
                dsimp only [stepDiscarding, discardDone, deliverToFrame, State.getCont,
                  State.setCont, State.enterUnwind, actionWithFuel]
                repeat' (first | rfl | split)
        | cons _ _ =>
            dsimp only [stepDiscarding, discardFrame, releaseFrameResources, State.leaveAct,
              beginCloseOwner, State.getVar, State.getIter, State.getAct, State.removeAct,
              State.getCont, State.setCont, actionWithFuel]
            repeat' (first | rfl | split)
    | running =>
        rcases x with ⟨f₀, m₀, hp, gl, cs, nc, lz, nl, vr, nv, it, ni, ow, no, na, nf, co, ce,
          frs, ac, nac, ct, nct, af, fb, rq, nfb, wl, fl⟩
        dsimp only [actionWithFuel] at hm ⊢
        subst hm
        cases frs with
        | nil =>
            dsimp only [stepCode, State.halt, actionWithFuel]
            cases rq.isEmpty <;> rfl
        | cons fr rest =>
            dsimp only [stepCode, State.halt, actionWithFuel]
            cases fr.pc with
            | none => rfl
            | some cp =>
                rcases cp with ⟨code, pc⟩
                dsimp only [State.halt, actionWithFuel]
                cases bp.instrAt code pc with
                | none => rfl
                | some instr =>
                    exact stepInstr_fuel bp
                      (State.mk f₀ .running hp gl cs nc lz nl vr nv it ni ow no na nf co ce
                        (fr :: rest) ac nac ct nct af fb rq nfb wl fl)
                      f _ rest instr
  rw [← state_fuel_idem s 0 f]
  exact hgen { s with fuel := 0 }

end Flick.Bytecode
