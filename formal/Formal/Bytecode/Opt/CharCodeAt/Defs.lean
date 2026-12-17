import Formal.Bytecode.Opt.CompareOrdBranch

/-!
# Fused `String.char_code_at` + `Option` Match Definitions (`#2111`)

Recognizes `String.char_code_at` (`.intrinsic opt (.pure id) [idx, str]`)
immediately followed by an `Option` match (`.matchBranch opt pat 2 4`,
`.drop opt`, optional `.literal v .unit`, `.jump 5`) at `pc = 0..4` when `rest`
(`pc ≥ 5`) never jumps into `1..4`, and rewrites `pc = 0` to
`.stringCharCodeAtBranch dst idx str 5 4` while preserving every index at
`pc ≥ 5`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for fused `String.char_code_at` + `Option` match rewriting (`#2111`). -/
structure CharCodeAtCand where
  opt : Nat
  id : Nat
  idx : Nat
  str : Nat
  pat : Nat
  dst : Option Nat
  rest : List BInstr

/-- Recognizes a fused `String.char_code_at` + `Option` match candidate at
`pc = 0..4` of `bf` when no instruction in `rest` (`pc ≥ 5`) jumps into `1..4`. -/
def charCodeAtCandidate (bf : BFunction) : Option CharCodeAtCand :=
  match bf.code with
  | .intrinsic opt (.pure id) [idx, str]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .jump 5
      :: .drop opt_n
      :: rest =>
      if opt == opt_m && opt == opt_d && opt == opt_n
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, idx, str, pat, none, rest⟩
      else none
  | .intrinsic opt (.pure id) [idx, str]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .literal v .unit
      :: .jump 5
      :: rest =>
      if opt == opt_m && opt == opt_d
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, idx, str, pat, some v, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `charCodeAtCandidate bf` matches, replacing `pc = 0` with
`.stringCharCodeAtBranch c.dst c.idx c.str 5 4` while keeping every index at
`pc ≥ 5` unchanged. -/
def optimizeCharCodeAtFn (bf : BFunction) : BFunction :=
  match charCodeAtCandidate bf with
  | some c =>
      let pad := match c.dst with
        | none => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .jump 5, .drop c.opt]
        | some v => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .literal v .unit, .jump 5]
      { bf with code := .stringCharCodeAtBranch c.dst c.idx c.str 5 4 :: (pad ++ c.rest) }
  | none => bf

def canOptimizeCharCodeAt (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Fuses eligible `String.char_code_at` + `Option` match sequences across `bp` (`#2111`). -/
def optimizeCharCodeAt (bp : BProgram) : BProgram :=
  if canOptimizeCharCodeAt bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeCharCodeAtFn bf) }
  else bp

theorem optimizeCharCodeAt_shell (bp : BProgram) :
    (optimizeCharCodeAt bp).shell = bp.shell := by
  unfold optimizeCharCodeAt
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeCharCodeAtFn
    cases charCodeAtCandidate bf <;> rfl
  · rfl

theorem optimizeCharCodeAt_globals (bp : BProgram) :
    (optimizeCharCodeAt bp).globals = bp.globals := by
  unfold optimizeCharCodeAt; split <;> rfl

theorem optimizeCharCodeAt_dictPool (bp : BProgram) :
    (optimizeCharCodeAt bp).dictPool = bp.dictPool := by
  unfold optimizeCharCodeAt; split <;> rfl

theorem optimizeCharCodeAt_directFunctions (bp : BProgram) :
    (optimizeCharCodeAt bp).directFunctions = bp.directFunctions := by
  unfold optimizeCharCodeAt; split <;> rfl

theorem getFunction_optimizeCharCodeAt {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) (code : CodeId) :
    (optimizeCharCodeAt bp).getFunction code =
      (bp.getFunction code).map optimizeCharCodeAtFn := by
  simp only [optimizeCharCodeAt, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeCharCodeAt (bp : BProgram) (c : CodeId) :
    (optimizeCharCodeAt bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeCharCodeAt_directFunctions]

theorem directInstrAt_none_of_getFunction_cc {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeCharCodeAt at hcan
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

theorem charCodeAtCandidate_spec {bf : BFunction} {cand : CharCodeAtCand}
    (hc : charCodeAtCandidate bf = some cand) :
    ((cand.dst = none ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.idx, cand.str]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .jump 5
        :: .drop cand.opt
        :: cand.rest) ∨
     (∃ v, cand.dst = some v ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.idx, cand.str]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .literal v .unit
        :: .jump 5
        :: cand.rest)) ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true ∧
    codeAvoidsPc cand.rest 4 = true := by
  unfold charCodeAtCandidate at hc
  split at hc
  · rename_i opt₀ id₀ idx₀ str₀ opt_m pat₀ opt_d opt_n rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inl ⟨rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · rename_i opt₀ id₀ idx₀ str₀ opt_m pat₀ opt_d v₀ rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨rfl, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inr ⟨v₀, rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..4` of a fused `String.char_code_at` site in `bp`. -/
def IsCharCodeAtMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 4) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ charCodeAtCandidate bf = some cand

theorem not_charCodeAtMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsCharCodeAtMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeCharCodeAt` -/

theorem scalarArmNum_optimizeCharCodeAtFn (bf : BFunction) :
    scalarArmNum (optimizeCharCodeAtFn bf) = scalarArmNum bf := by
  unfold optimizeCharCodeAtFn
  cases h : charCodeAtCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := charCodeAtCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold scalarArmNum; dsimp only; rw [hcode]; try rfl)

theorem scalarPerformFast_optimizeCharCodeAt {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeCharCodeAt bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeCharCodeAt hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeCharCodeAtFn]

theorem unitMemoArm_optimizeCharCodeAtFn (bf : BFunction) :
    unitMemoArm (optimizeCharCodeAtFn bf) = unitMemoArm bf := by
  unfold optimizeCharCodeAtFn
  cases h : charCodeAtCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := charCodeAtCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold unitMemoArm; dsimp only; rw [hcode]; try rfl)

theorem unitMemoPerformFast_optimizeCharCodeAt {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeCharCodeAt bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeCharCodeAt hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeCharCodeAtFn]

theorem tryBodyForwardOk_optimizeCharCodeAtFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeCharCodeAtFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeCharCodeAtFn
  cases h : charCodeAtCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := charCodeAtCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeCharCodeAt {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeCharCodeAt bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeCharCodeAt_shell, optimizeCharCodeAt_globals]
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
                · rw [getFunction_optimizeCharCodeAt hcan, getFunction_optimizeCharCodeAt hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeCharCodeAtFn]
                · rfl
  · rfl

theorem directCallFast_optimizeCharCodeAt {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeCharCodeAt bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeCharCodeAt bp).globals = bp.globals := optimizeCharCodeAt_globals bp
  have hlu : ((optimizeCharCodeAt bp).getFunction code).orElse
        (fun _ => (optimizeCharCodeAt bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeCharCodeAtFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeCharCodeAt hcan, getDirectFunction_optimizeCharCodeAt]
  have hisSome : (((optimizeCharCodeAt bp).getFunction code).orElse
        (fun _ => (optimizeCharCodeAt bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeCharCodeAt bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeCharCodeAtFn fn).params = fn.params := by
          unfold optimizeCharCodeAtFn; cases charCodeAtCandidate fn <;> rfl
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

theorem stepInstr_optimizeCharCodeAt_eq {bp : BProgram}
    (hcan : canOptimizeCharCodeAt bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeCharCodeAt bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeCharCodeAt bp).shell = bp.shell := optimizeCharCodeAt_shell bp
  have hglob : (optimizeCharCodeAt bp).globals = bp.globals := optimizeCharCodeAt_globals bp
  have hpool : (optimizeCharCodeAt bp).dictPool = bp.dictPool := optimizeCharCodeAt_dictPool bp
  have hfn_some : ∀ c, ((optimizeCharCodeAt bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeCharCodeAt hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeCharCodeAt hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeCharCodeAt hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeCharCodeAt hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeCharCodeAt hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeCharCodeAt hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_cc {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsCharCodeAtMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsCharCodeAtMidPc bp) x)) s s := by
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
