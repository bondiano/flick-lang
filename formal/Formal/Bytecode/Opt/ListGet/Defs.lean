import Formal.Bytecode.Opt.JoinCalls

/-!
# Fused `List.get` + `Option` Match Definitions (`#1858`)

Recognizes `List.get` (`.intrinsic opt (.pure id) [idx, lst]`) immediately
followed by an `Option` match (`.matchBranch opt pat 2 4`, `.drop opt`,
optional `.literal v .unit`, `.jump 5`) at `pc = 0..4` when `rest` (`pc ≥ 5`)
never jumps into `1..4`, and rewrites `pc = 0` to
`.listGetBranch dst idx lst 5 4` while preserving every index at `pc ≥ 5`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for fused `List.get` + `Option` match rewriting (`#1858`). -/
structure ListGetCand where
  opt : Nat
  id : Nat
  idx : Nat
  lst : Nat
  pat : Nat
  dst : Option Nat
  rest : List BInstr

/-- Recognizes a fused `List.get` + `Option` match candidate at `pc = 0..4` of
`bf` when no instruction in `rest` (`pc ≥ 5`) jumps into `1..4`. -/
def listGetCandidate (bf : BFunction) : Option ListGetCand :=
  match bf.code with
  | .intrinsic opt (.pure id) [idx, lst]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .jump 5
      :: .drop opt_n
      :: rest =>
      if opt == opt_m && opt == opt_d && opt == opt_n
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, idx, lst, pat, none, rest⟩
      else none
  | .intrinsic opt (.pure id) [idx, lst]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .literal v .unit
      :: .jump 5
      :: rest =>
      if opt == opt_m && opt == opt_d
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, idx, lst, pat, some v, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `listGetCandidate bf` matches, replacing `pc = 0` with
`.listGetBranch c.dst c.idx c.lst 5 4` while keeping every index at `pc ≥ 5`
unchanged. -/
def optimizeListGetFn (bf : BFunction) : BFunction :=
  match listGetCandidate bf with
  | some c =>
      let pad := match c.dst with
        | none => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .jump 5, .drop c.opt]
        | some v => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .literal v .unit, .jump 5]
      { bf with code := .listGetBranch c.dst c.idx c.lst 5 4 :: (pad ++ c.rest) }
  | none => bf

def canOptimizeListGet (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Fuses eligible `List.get` + `Option` match sequences across `bp` (`#1858`). -/
def optimizeListGet (bp : BProgram) : BProgram :=
  if canOptimizeListGet bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeListGetFn bf) }
  else bp

theorem optimizeListGet_shell (bp : BProgram) :
    (optimizeListGet bp).shell = bp.shell := by
  unfold optimizeListGet
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeListGetFn
    cases listGetCandidate bf <;> rfl
  · rfl

theorem optimizeListGet_globals (bp : BProgram) :
    (optimizeListGet bp).globals = bp.globals := by
  unfold optimizeListGet; split <;> rfl

theorem optimizeListGet_dictPool (bp : BProgram) :
    (optimizeListGet bp).dictPool = bp.dictPool := by
  unfold optimizeListGet; split <;> rfl

theorem optimizeListGet_directFunctions (bp : BProgram) :
    (optimizeListGet bp).directFunctions = bp.directFunctions := by
  unfold optimizeListGet; split <;> rfl

theorem getFunction_optimizeListGet {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) (code : CodeId) :
    (optimizeListGet bp).getFunction code =
      (bp.getFunction code).map optimizeListGetFn := by
  simp only [optimizeListGet, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeListGet (bp : BProgram) (c : CodeId) :
    (optimizeListGet bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeListGet_directFunctions]

theorem directInstrAt_none_of_getFunction_lg {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeListGet at hcan
  have hdisj := (Bool.and_eq_true _ _ |>.mp hcan).2
  unfold BProgram.directInstrAt BProgram.getDirectFunction
  generalize bp.directFunctions = dfs at hdisj ⊢
  induction dfs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hdisj
      dsimp only [List.find?]
      cases hhd : hd.1 == code
      · exact ih hdisj.2
      · have heq : hd.1 = code := beq_iff_eq.mp hhd
        have hnone := hdisj.1
        rw [heq, hfn] at hnone
        nomatch hnone

theorem listGetCandidate_spec {bf : BFunction} {cand : ListGetCand}
    (hc : listGetCandidate bf = some cand) :
    ((cand.dst = none ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.idx, cand.lst]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .jump 5
        :: .drop cand.opt
        :: cand.rest) ∨
     (∃ v, cand.dst = some v ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.idx, cand.lst]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .literal v .unit
        :: .jump 5
        :: cand.rest)) ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true ∧
    codeAvoidsPc cand.rest 4 = true := by
  unfold listGetCandidate at hc
  split at hc
  · rename_i opt₀ id₀ idx₀ lst₀ opt_m pat₀ opt_d opt_n rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inl ⟨rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · rename_i opt₀ id₀ idx₀ lst₀ opt_m pat₀ opt_d v₀ rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨rfl, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inr ⟨v₀, rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..4` of a fused `List.get` site in `bp`. -/
def IsListGetMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 4) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ listGetCandidate bf = some cand

theorem not_listGetMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsListGetMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeListGet` -/

theorem scalarArmNum_optimizeListGetFn (bf : BFunction) :
    scalarArmNum (optimizeListGetFn bf) = scalarArmNum bf := by
  unfold optimizeListGetFn
  cases h : listGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := listGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold scalarArmNum; dsimp only; rw [hcode]; try rfl)

theorem scalarPerformFast_optimizeListGet {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeListGet bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeListGet hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeListGetFn]

theorem unitMemoArm_optimizeListGetFn (bf : BFunction) :
    unitMemoArm (optimizeListGetFn bf) = unitMemoArm bf := by
  unfold optimizeListGetFn
  cases h : listGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := listGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold unitMemoArm; dsimp only; rw [hcode]; try rfl)

theorem unitMemoPerformFast_optimizeListGet {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeListGet bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeListGet hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeListGetFn]

theorem tryBodyForwardOk_optimizeListGetFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeListGetFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeListGetFn
  cases h : listGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := listGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeListGet {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeListGet bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeListGet_shell, optimizeListGet_globals]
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
                · rw [getFunction_optimizeListGet hcan, getFunction_optimizeListGet hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeListGetFn]
                · rfl
  · rfl

theorem directCallFast_optimizeListGet {bp : BProgram}
    (hcan : canOptimizeListGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeListGet bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeListGet bp).globals = bp.globals := optimizeListGet_globals bp
  have hlu : ((optimizeListGet bp).getFunction code).orElse
        (fun _ => (optimizeListGet bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeListGetFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeListGet hcan, getDirectFunction_optimizeListGet]
  have hisSome : (((optimizeListGet bp).getFunction code).orElse
        (fun _ => (optimizeListGet bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeListGet bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeListGetFn fn).params = fn.params := by
          unfold optimizeListGetFn; cases listGetCandidate fn <;> rfl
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

theorem stepInstr_optimizeListGet_eq {bp : BProgram}
    (hcan : canOptimizeListGet bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeListGet bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeListGet bp).shell = bp.shell := optimizeListGet_shell bp
  have hglob : (optimizeListGet bp).globals = bp.globals := optimizeListGet_globals bp
  have hpool : (optimizeListGet bp).dictPool = bp.dictPool := optimizeListGet_dictPool bp
  have hfn_some : ∀ c, ((optimizeListGet bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeListGet hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeListGet hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeListGet hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeListGet hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeListGet hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeListGet hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_lg {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsListGetMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsListGetMidPc bp) x)) s s := by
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
