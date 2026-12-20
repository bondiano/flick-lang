import Formal.Bytecode.Opt.ScalarizeCall.Defs

/-!
# Preservation Lemmas for Scalarized Aggregate Calls (`#1819`)

Proves `BadScalarize` safety and instruction-step preservation for all
unchanged PCs under `optimizeScalarizeCalls`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- True if `(code, pc)` is an interior PC `1..5` of a rewritten scalarize site. -/
def IsScalarizeMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ scalarizeCandidate bp bf = some cand

/-- Combined safety invariant for `optimizeScalarizeCalls`: no frame sits at an
interior PC `1..5` of a rewritten site OR at an undefined function ID outside `bp`. -/
def BadScalarize (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  IsScalarizeMidPc bp code pc ∨ (bp.getFunction code).isNone = true

theorem not_badScalarize_zero {bp : BProgram} (c : CodeId)
    (hs : (bp.shell.getFunction c).isSome = true) :
    ¬ BadScalarize bp c 0 := by
  rintro (⟨h15, _⟩ | hnone)
  · omega
  · rw [shell_getFunction_isSome] at hs
    cases h : bp.getFunction c <;> simp [h] at hs hnone

theorem optimizeScalarizeFn_of_pc_ge_6 (bp : BProgram) (scalCode : CodeId) (bf : BFunction)
    {pc : Nat} (hpc : 6 ≤ pc) :
    (optimizeScalarizeFn bp scalCode bf).code[pc]? = bf.code[pc]? := by
  unfold optimizeScalarizeFn
  cases hcand : scalarizeCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := scalarizeCandidate_spec hcand
      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 6 := ⟨pc - 6, by omega⟩
      rw [hcode]; rfl

theorem scalarArmNum_optimizeScalarizeFn (bp : BProgram) (scalCode : CodeId) (bf : BFunction) :
    scalarArmNum (optimizeScalarizeFn bp scalCode bf) = scalarArmNum bf := by
  unfold optimizeScalarizeFn
  cases hcand : scalarizeCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := scalarizeCandidate_spec hcand
      unfold scalarArmNum; dsimp only; rw [hcode]

theorem unitMemoArm_optimizeScalarizeFn (bp : BProgram) (scalCode : CodeId) (bf : BFunction) :
    unitMemoArm (optimizeScalarizeFn bp scalCode bf) = unitMemoArm bf := by
  unfold optimizeScalarizeFn
  cases hcand : scalarizeCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := scalarizeCandidate_spec hcand
      unfold unitMemoArm; simp [hcode]

theorem tryBodyForwardOk_optimizeScalarizeFn (bp : BProgram) (scalCode : CodeId)
    (bf : BFunction) (callee : CodeId) :
    tryBodyForwardOk (optimizeScalarizeFn bp scalCode bf) callee = tryBodyForwardOk bf callee := by
  unfold optimizeScalarizeFn
  cases hcand : scalarizeCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := scalarizeCandidate_spec hcand
      unfold tryBodyForwardOk; simp [hcode]

theorem scalarPerformFast_optimizeScalarizeCalls {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeScalarizeCalls bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeScalarizeCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeScalarizeFn]

theorem unitMemoPerformFast_optimizeScalarizeCalls {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeScalarizeCalls bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeScalarizeCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeScalarizeFn]

theorem tryCallFast_optimizeScalarizeCalls {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeScalarizeCalls bp) sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc := by
  have hsh : (optimizeScalarizeCalls bp).shell = bp.shell := optimizeScalarizeCalls_shell bp
  have hglob : (optimizeScalarizeCalls bp).globals = bp.globals := optimizeScalarizeCalls_globals bp
  unfold tryCallFast
  simp only [hsh, hglob, getFunction_optimizeScalarizeCalls hcan]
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
                · cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeScalarizeFn]
                · rfl
  · rfl

theorem directCallFast_optimizeScalarizeCalls {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dsts : List Nat) (code : Nat) (args : List Nat)
    (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool)
    (hne : code ≠ freshDirectCodeId bp) :
    directCallFast (optimizeScalarizeCalls bp) sBase f rest
        dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest
        dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeScalarizeCalls bp).globals = bp.globals := optimizeScalarizeCalls_globals bp
  have hdir_bp : bp.directFunctions = [] := by
    unfold canScalarizeCalls at hcan
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
    exact hcan.1.2
  have hgd_bp : bp.getDirectFunction code = none := by
    simp [BProgram.getDirectFunction, hdir_bp]
  have hgd_bp' : (optimizeScalarizeCalls bp).getDirectFunction code = none :=
    getDirectFunction_optimizeScalarizeCalls_ne hcan hne
  have hlu : ((optimizeScalarizeCalls bp).getFunction code).orElse
        (fun _ => (optimizeScalarizeCalls bp).getDirectFunction code) =
      (bp.getFunction code).map (optimizeScalarizeFn bp (freshDirectCodeId bp)) := by
    rw [getFunction_optimizeScalarizeCalls hcan, hgd_bp']
    cases bp.getFunction code <;> rfl
  have hlu_bp : (bp.getFunction code).orElse (fun _ => bp.getDirectFunction code) =
      bp.getFunction code := by
    rw [hgd_bp]; cases bp.getFunction code <;> rfl
  have hisSome : (((optimizeScalarizeCalls bp).getFunction code).orElse
        (fun _ => (optimizeScalarizeCalls bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu, hlu_bp]; cases bp.getFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeScalarizeCalls bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu, hlu_bp]
    cases bp.getFunction code with
    | none => rfl
    | some fn =>
        simp only [Option.map_some, directEnterFrame, optimizeScalarizeFn_params]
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

theorem no_scalarize_in_bp {bp : BProgram} (hcan : canScalarizeCalls bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreScalarize (freshDirectCodeId bp) i = true := by
  unfold canScalarizeCalls at hcan
  simp only [Bool.and_eq_true] at hcan
  unfold BProgram.instrAt BProgram.getFunction at hins
  cases hfnd : bp.functions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.functions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hcan.2) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

theorem stepInstr_preScalarize_eq {bp : BProgram} (hcan : canScalarizeCalls bp = true)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreScalarize (freshDirectCodeId bp) i = true) :
    stepInstr (optimizeScalarizeCalls bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeScalarizeCalls bp).shell = bp.shell := optimizeScalarizeCalls_shell bp
  have hglob : (optimizeScalarizeCalls bp).globals = bp.globals := optimizeScalarizeCalls_globals bp
  have hpool : (optimizeScalarizeCalls bp).dictPool = bp.dictPool := optimizeScalarizeCalls_dictPool bp
  have hfn_some : ∀ c, ((optimizeScalarizeCalls bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeScalarizeCalls hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeScalarizeCalls hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeScalarizeCalls hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeScalarizeCalls hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      have hne : code ≠ freshDirectCodeId bp := by simpa [isPreScalarize] using hpre
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeScalarizeCalls hcan _ _ _ _ _ _ _ _ false hne]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      have hne : code ≠ freshDirectCodeId bp := by simpa [isPreScalarize] using hpre
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeScalarizeCalls hcan _ _ _ _ _ _ _ _ true hne]
  | returnMulti _ => nomatch hpre
  | listGetBranch _ _ _ _ _ => nomatch hpre
  | stringCharCodeAtBranch _ _ _ _ _ => nomatch hpre
  | seqNextBranch _ _ _ _ _ => nomatch hpre
  | hamtGetBranch _ _ _ _ _ _ => nomatch hpre
  | switchTag _ _ _ => nomatch hpre
  | compareOrdBranch _ _ _ _ _ => nomatch hpre
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_sc {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (BadScalarize bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (BadScalarize bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
