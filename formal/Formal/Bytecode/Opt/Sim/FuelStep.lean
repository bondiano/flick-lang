import Formal.Bytecode.Opt.Sim.FuelOp

/-!
# Fuel-Invariance of `stepFused`, `stepInstr`, and `stepByteNoFuel` (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem findHandlerFrame_fuel (s : State) (f eff op : Nat) (ab bl : List Frame) :
    findHandlerFrame { s with fuel := f } eff op ab bl = findHandlerFrame s eff op ab bl := by
  induction bl generalizing ab with
  | nil => rfl
  | cons hd tl ih =>
      unfold findHandlerFrame
      cases hd.dest with
      | handle actId _ =>
          dsimp only
          have hga : ({ s with fuel := f } : State).getAct actId = s.getAct actId := by
            cases s; rfl
          rw [hga]
          cases s.getAct actId with
          | none => exact ih _
          | some act =>
              dsimp only
              cases act.ops.find? (fun o => o.effect == eff && o.name == op) with
              | none => exact ih _
              | some _ => rfl
      | _ => exact ih _

theorem scalarPerformFast_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (dst eff op arg : Nat) :
    scalarPerformFast bp { s with fuel := f, frames := fr :: rest } fr rest dst eff op arg =
      (scalarPerformFast bp { s with frames := fr :: rest } fr rest dst eff op arg).map
        (fun sf => { sf with fuel := f }) := by
  have hf : ∀ f1 : Frame,
      findHandlerFrame { s with fuel := f, frames := fr :: rest } eff op [] (f1 :: rest) =
        findHandlerFrame { s with frames := fr :: rest } eff op [] (f1 :: rest) := by
    intro f1
    have h1 := findHandlerFrame_fuel { s with frames := fr :: rest } f eff op [] (f1 :: rest)
    have h2 : ({ { s with frames := fr :: rest } with fuel := f } : State) =
        { s with fuel := f, frames := fr :: rest } := by cases s; rfl
    rw [← h2, h1]
  unfold scalarPerformFast
  cases fr.takeLocal arg with
  | none => rfl
  | some p =>
      rcases p with ⟨v, f1⟩
      cases v <;> try rfl
      dsimp only
      rw [hf f1]
      cases s
      dsimp only
      repeat' (first | rfl | split)

theorem unitMemoPerformFast_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (dst eff op unit : Nat) :
    unitMemoPerformFast bp { s with fuel := f, frames := fr :: rest } fr rest dst eff op unit =
      (unitMemoPerformFast bp { s with frames := fr :: rest } fr rest dst eff op unit).map
        (fun sf => { sf with fuel := f }) := by
  have hf : ∀ f1 : Frame,
      findHandlerFrame { s with fuel := f, frames := fr :: rest } eff op [] (f1 :: rest) =
        findHandlerFrame { s with frames := fr :: rest } eff op [] (f1 :: rest) := by
    intro f1
    have h1 := findHandlerFrame_fuel { s with frames := fr :: rest } f eff op [] (f1 :: rest)
    have h2 : ({ { s with frames := fr :: rest } with fuel := f } : State) =
        { s with fuel := f, frames := fr :: rest } := by cases s; rfl
    rw [← h2, h1]
  unfold unitMemoPerformFast
  cases fr.takeLocal unit with
  | none => rfl
  | some p =>
      rcases p with ⟨v, f1⟩
      cases v <;> try rfl
      dsimp only
      rw [hf f1]
      cases s
      dsimp only
      repeat' (first | rfl | split)

theorem tryCallFast_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast bp { s with fuel := f, frames := fr :: rest } fr rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =
      (tryCallFast bp { s with frames := fr :: rest } fr rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc).map
        (fun sf => { sf with fuel := f }) := by
  have hglob : ∀ g, ({ s with fuel := f, frames := fr :: rest } : State).getGlobal g =
      ({ s with frames := fr :: rest } : State).getGlobal g := by
    intro g; cases s; rfl
  unfold tryCallFast
  simp only [hglob]
  split
  · cases args with
    | nil => rfl
    | cons a as =>
        cases as with
        | cons _ _ => rfl
        | nil =>
            dsimp only
            cases fr.takeLocal a with
            | none => rfl
            | some p =>
                rcases p with ⟨v, f1⟩
                cases s
                dsimp only [pushCallFrame]
                repeat' (first | rfl | split)
  · rfl

theorem directCallFast_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame)
    (dsts : List Nat) (code : Nat) (args : List Nat)
    (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast bp { s with fuel := f, frames := fr :: rest } fr rest
        dsts code args guardGlobals hitPc isTail =
      (directCallFast bp { s with frames := fr :: rest } fr rest
        dsts code args guardGlobals hitPc isTail).map
        (fun sf => { sf with fuel := f }) := by
  have hglob : ∀ g, ({ s with fuel := f, frames := fr :: rest } : State).getGlobal g =
      ({ s with frames := fr :: rest } : State).getGlobal g := by
    intro g; cases s; rfl
  unfold directCallFast
  simp only [hglob]
  split
  · rfl
  · cases takeLocals fr args with
    | none => rfl
    | some p =>
        rcases p with ⟨vs, f1⟩
        cases s
        dsimp only [pushDirectFrame, directEnterFrame]
        repeat' (first | rfl | split)

theorem returnMultiFrom_fuel (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (vs : List Val) :
    returnMultiFrom { s with fuel := f } fr rest vs =
      actionWithFuel f (returnMultiFrom s fr rest vs) := by
  unfold returnMultiFrom
  cases s
  dsimp only [releaseFrameResources, deliverMultiToFrame, State.getVar, State.getIter,
    State.halt, actionWithFuel]
  repeat' (first | rfl | split)

theorem stepFused_fuel (bp : BProgram) (s : State) (f : Nat)
    (fr : Frame) (rest : List Frame) (i : BInstr) :
    stepFused bp { s with fuel := f } fr rest i =
      actionWithFuel f (stepFused bp s fr rest i) := by
  cases i with
  | performScalar dst eff op arg =>
      dsimp only [stepFused, stepOpt]
      have hsf := scalarPerformFast_fuel bp s f fr rest dst eff op arg
      have hs_eq : ({ { s with fuel := f } with frames := fr :: rest } : State) =
          { s with fuel := f, frames := fr :: rest } := by cases s; rfl
      rw [hs_eq, hsf]
      cases scalarPerformFast bp { s with frames := fr :: rest } fr rest dst eff op arg with
      | some sf => rfl
      | none => exact stepOp_fuel bp.shell s f fr rest dst (.perform eff op [] [arg])
  | performUnitMemo dst eff op unit =>
      dsimp only [stepFused, stepOpt]
      have hsf := unitMemoPerformFast_fuel bp s f fr rest dst eff op unit
      have hs_eq : ({ { s with fuel := f } with frames := fr :: rest } : State) =
          { s with fuel := f, frames := fr :: rest } := by cases s; rfl
      rw [hs_eq, hsf]
      cases unitMemoPerformFast bp { s with frames := fr :: rest } fr rest dst eff op unit with
      | some sf => rfl
      | none => exact stepOp_fuel bp.shell s f fr rest dst (.perform eff op [] [unit])
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepFused, stepOpt]
      have htf := tryCallFast_fuel bp s f fr rest dst bodyCode calleeCode
        prependSelf guardGlobals args selCode selCaptures hitPc
      have hs_eq : ({ { s with fuel := f } with frames := fr :: rest } : State) =
          { s with fuel := f, frames := fr :: rest } := by cases s; rfl
      rw [hs_eq, htf]
      cases tryCallFast bp { s with frames := fr :: rest } fr rest dst bodyCode calleeCode
          prependSelf guardGlobals args selCode selCaptures hitPc <;>
        (cases s; rfl)
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepFused, stepOpt]
      have hdf := directCallFast_fuel bp s f fr rest dsts code args guardGlobals hitPc false
      have hs_eq : ({ { s with fuel := f } with frames := fr :: rest } : State) =
          { s with fuel := f, frames := fr :: rest } := by cases s; rfl
      rw [hs_eq, hdf]
      cases directCallFast bp { s with frames := fr :: rest } fr rest
          dsts code args guardGlobals hitPc false <;>
        (cases s; rfl)
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepFused, stepOpt]
      have hdf := directCallFast_fuel bp s f fr rest dsts code args guardGlobals hitPc true
      have hs_eq : ({ { s with fuel := f } with frames := fr :: rest } : State) =
          { s with fuel := f, frames := fr :: rest } := by cases s; rfl
      rw [hs_eq, hdf]
      cases directCallFast bp { s with frames := fr :: rest } fr rest
          dsts code args guardGlobals hitPc true <;>
        (cases s; rfl)
  | returnMulti values =>
      dsimp only [stepFused, stepOpt]
      cases takeLocals fr values with
      | none => cases s; rfl
      | some p => exact returnMultiFrom_fuel s f p.2 rest p.1
  | listGetBranch dst index list somePc nonePc =>
      dsimp only [stepFused, stepOpt]
      cases takeLocals fr [index, list] with
      | none => cases s; rfl
      | some p => cases dst <;> cases s <;> rfl
  | stringCharCodeAtBranch dst index string somePc nonePc =>
      dsimp only [stepFused, stepOpt]
      cases takeLocals fr [index, string] with
      | none => cases s; rfl
      | some p => cases dst <;> cases s <;> rfl
  | compareOrdBranch left right ltPc eqPc gtPc =>
      dsimp only [stepFused, stepOpt]
      cases takeLocals fr [left, right] with
      | none => cases s; rfl
      | some p => cases s; rfl
  | seqNextBranch dst iter somePc nonePc fallbackPc =>
      cases s
      dsimp only [stepFused, stepOpt, State.getIter, State.setIter, State.halt, actionWithFuel]
      repeat' (first | rfl | split)
  | hamtGetBranch dst key map somePc nonePc fallbackPc =>
      dsimp only [stepFused, stepOpt]
      cases takeLocals fr [key, map] with
      | none => cases s; rfl
      | some p => cases dst <;> cases s <;> rfl
  | switchTag obj arms defaultPc =>
      dsimp only [stepFused, stepOpt]
      cases fr.getLocal obj with
      | none => cases s; rfl
      | some _ => cases arms <;> cases s <;> rfl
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
               State.getGlobal, State.halt, storeTop, actionWithFuel])
          -- `split` cannot reuse an `all … = true` guard that `simp` rewrote to `∀`
          | (simp only [Bool.and_eq_true, List.all_eq_true]; split)))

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
        dsimp only [State.getOwner, State.setOwner, State.reclaimLeases, actionWithFuel]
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
                | none =>
                    cases bp.directInstrAt code pc with
                    | none => rfl
                    | some instr =>
                        exact stepInstr_fuel bp
                          (State.mk f₀ .running hp gl cs nc lz nl vr nv it ni ow no na nf co ce
                            (fr :: rest) ac nac ct nct af fb rq nfb wl fl)
                          f _ rest instr
                | some instr =>
                    exact stepInstr_fuel bp
                      (State.mk f₀ .running hp gl cs nc lz nl vr nv it ni ow no na nf co ce
                        (fr :: rest) ac nac ct nct af fb rq nfb wl fl)
                      f _ rest instr
  rw [← state_fuel_idem s 0 f]
  exact hgen { s with fuel := 0 }

end Flick.Bytecode
