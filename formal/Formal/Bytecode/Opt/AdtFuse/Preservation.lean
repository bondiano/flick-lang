import Formal.Bytecode.Opt.AdtFuse.Defs

/-!
# Helper-Lookup Preservation Under `optimizeAdtFuse` (`#2115`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem scalarArmNum_optimizeAdtFuseFn (bf : BFunction) :
    scalarArmNum (optimizeAdtFuseFn bf) = scalarArmNum bf := by
  unfold optimizeAdtFuseFn
  cases h : adtFuseCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hspec, _⟩ := adtFuseCandidate_spec h
      cases c with
      | someFold => unfold scalarArmNum; dsimp only; rw [hspec]; rfl
      | projDropFold =>
          rcases hspec with ⟨hcode, _⟩
          unfold scalarArmNum; dsimp only; rw [hcode]; rfl
      | noneFold => unfold scalarArmNum; dsimp only; rw [hspec]; rfl
      | boolFold =>
          rcases hspec with ⟨hcode, _⟩
          unfold scalarArmNum; dsimp only; rw [hcode]; rfl

theorem scalarPerformFast_optimizeAdtFuse {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeAdtFuse bp) sBase f rest dst effect op arg =
      scalarPerformFast bp sBase f rest dst effect op arg := by
  unfold scalarPerformFast
  cases f.takeLocal arg with
  | none => rfl
  | some p =>
      rcases p with ⟨v, f1⟩
      cases v <;> try rfl
      dsimp only
      cases findHandlerFrame sBase effect op [] (f1 :: rest) with
      | none => rfl
      | some h =>
          rcases h with ⟨_, _, _, _, iop⟩
          dsimp only
          cases iop.cls <;> try rfl
          cases iop.fnVal <;> try rfl
          rename_i cid; dsimp only
          cases sBase.heap.get cid with
          | none => rfl
          | some e =>
              rcases e with ⟨rc, obj⟩
              cases obj <;> try rfl
              rename_i armCode caps
              cases caps with
              | nil => rfl
              | cons c0 cs =>
                  cases c0 <;> try rfl
                  cases cs <;> try rfl
                  dsimp only; split
                  · rfl
                  · rw [getFunction_optimizeAdtFuse hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeAdtFuseFn]

theorem unitMemoArm_optimizeAdtFuseFn (bf : BFunction) :
    unitMemoArm (optimizeAdtFuseFn bf) = unitMemoArm bf := by
  unfold optimizeAdtFuseFn
  cases h : adtFuseCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hspec, _⟩ := adtFuseCandidate_spec h
      cases c with
      | someFold => unfold unitMemoArm; dsimp only; rw [hspec]; rfl
      | projDropFold =>
          rcases hspec with ⟨hcode, _⟩
          unfold unitMemoArm; dsimp only; rw [hcode]; rfl
      | noneFold => unfold unitMemoArm; dsimp only; rw [hspec]; rfl
      | boolFold =>
          rcases hspec with ⟨hcode, _⟩
          unfold unitMemoArm; dsimp only; rw [hcode]; rfl

theorem unitMemoPerformFast_optimizeAdtFuse {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeAdtFuse bp) sBase f rest dst effect op unit =
      unitMemoPerformFast bp sBase f rest dst effect op unit := by
  unfold unitMemoPerformFast
  cases f.takeLocal unit with
  | none => rfl
  | some p =>
      rcases p with ⟨v, f1⟩
      cases v <;> try rfl
      dsimp only
      cases findHandlerFrame sBase effect op [] (f1 :: rest) with
      | none => rfl
      | some h =>
          rcases h with ⟨_, _, _, _, iop⟩
          dsimp only
          cases iop.cls <;> try rfl
          cases iop.fnVal <;> try rfl
          rename_i cid; dsimp only
          cases sBase.heap.get cid with
          | none => rfl
          | some e =>
              rcases e with ⟨rc, obj⟩
              cases obj <;> try rfl
              rename_i armCode caps
              cases caps with
              | nil => rfl
              | cons c0 cs =>
                  cases c0 <;> try rfl
                  cases cs <;> try rfl
                  dsimp only; split
                  · rfl
                  · rw [getFunction_optimizeAdtFuse hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeAdtFuseFn]

theorem tryBodyForwardOk_optimizeAdtFuseFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeAdtFuseFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeAdtFuseFn
  cases h : adtFuseCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hspec, _⟩ := adtFuseCandidate_spec h
      cases c with
      | someFold => dsimp only [AdtFuseSpec] at hspec; simp [tryBodyForwardOk, hspec]
      | projDropFold => rcases hspec with ⟨hcode, _⟩; simp [tryBodyForwardOk, hcode]
      | noneFold => dsimp only [AdtFuseSpec] at hspec; simp [tryBodyForwardOk, hspec]
      | boolFold => rcases hspec with ⟨hcode, _⟩; simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeAdtFuse {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeAdtFuse bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeAdtFuse_shell, optimizeAdtFuse_globals]
  split
  · cases args with
    | nil => rfl
    | cons a as =>
        cases as with
        | cons _ _ => rfl
        | nil =>
            dsimp only
            cases f.takeLocal a with
            | none => rfl
            | some p =>
                dsimp only
                split
                · rw [getFunction_optimizeAdtFuse hcan, getFunction_optimizeAdtFuse hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeAdtFuseFn]
                · rfl
  · rfl

theorem directCallFast_optimizeAdtFuse {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeAdtFuse bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeAdtFuse bp).globals = bp.globals := optimizeAdtFuse_globals bp
  have hlu : ((optimizeAdtFuse bp).getFunction code).orElse
        (fun _ => (optimizeAdtFuse bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeAdtFuseFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeAdtFuse hcan, getDirectFunction_optimizeAdtFuse]
  have hisSome : (((optimizeAdtFuse bp).getFunction code).orElse
        (fun _ => (optimizeAdtFuse bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeAdtFuse bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeAdtFuseFn fn).params = fn.params := by
          unfold optimizeAdtFuseFn
          cases adtFuseCandidate fn with
          | none => rfl
          | some c => cases c <;> rfl
        simp only [Option.map_some, Option.orElse_some, directEnterFrame, hpr]
    | none =>
        simp only [Option.map_none, Option.orElse_none]
  unfold directCallFast
  simp only [hglob, hisSome]
  split
  · rfl
  · cases takeLocals f args with
    | none => rfl
    | some p =>
        dsimp only
        split
        · rfl
        · split
          · exact hpush _ _ _
          · cases dsts with
            | nil => rfl
            | cons d0 ds0 =>
                cases ds0 <;> exact hpush _ _ _

theorem stepInstr_optimizeAdtFuse_eq {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeAdtFuse bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeAdtFuse bp).shell = bp.shell := optimizeAdtFuse_shell bp
  have hglob : (optimizeAdtFuse bp).globals = bp.globals := optimizeAdtFuse_globals bp
  have hpool : (optimizeAdtFuse bp).dictPool = bp.dictPool := optimizeAdtFuse_dictPool bp
  have hfn_some : ∀ c, ((optimizeAdtFuse bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeAdtFuse hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeAdtFuse hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeAdtFuse hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeAdtFuse hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeAdtFuse hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeAdtFuse hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_af {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsAdtFuseMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsAdtFuseMidPc bp) x)) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s'))
        ⟨rfl, Or.inr hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, Or.inr (hsafe resp w)⟩

end Flick.Bytecode
