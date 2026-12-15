import Formal.Bytecode.Opt.ListGet

/-!
# Fused 3-Way `PrimitiveCompare` + `Ordering` Match Definitions (`#1849`)

Recognizes `PrimitiveCompare` (`.intrinsic ord (.pure id) [left, right]`)
immediately followed by a 3-way `Ordering` `matchBranch` chain
(`.matchBranch ord pat1 2 4`, `.drop ord`, `.jump 7`,
`.matchBranch ord pat2 5 6`, `.drop ord`, `.drop ord`) at `pc = 0..6` when
`rest` (`pc ≥ 7`) never jumps into `1..6`, and rewrites `pc = 0` to
`.compareOrdBranch left right 7 6 5` while preserving every index at `pc ≥ 7`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for fused 3-way `PrimitiveCompare` + `Ordering` match
rewriting (`#1849`). -/
structure CompareOrdCand where
  ord : Nat
  id : Nat
  left : Nat
  right : Nat
  pat1 : Nat
  pat2 : Nat
  rest : List BInstr

/-- Recognizes a fused 3-way `PrimitiveCompare` + `Ordering` match candidate at
`pc = 0..6` of `bf` when no instruction in `rest` (`pc ≥ 7`) jumps into `1..6`. -/
def compareOrdCandidate (bf : BFunction) : Option CompareOrdCand :=
  match bf.code with
  | .intrinsic ord (.pure id) [left, right]
      :: .matchBranch ord_m1 pat1 2 4
      :: .drop ord_d1
      :: .jump 7
      :: .matchBranch ord_m2 pat2 5 6
      :: .drop ord_d2
      :: .drop ord_d3
      :: rest =>
      if ord == ord_m1 && ord == ord_d1 && ord == ord_m2
          && ord == ord_d2 && ord == ord_d3
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4
          && codeAvoidsPc rest 5 && codeAvoidsPc rest 6 then
        some ⟨ord, id, left, right, pat1, pat2, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `compareOrdCandidate bf` matches, replacing `pc = 0` with
`.compareOrdBranch c.left c.right 7 6 5` while keeping every index at `pc ≥ 7`
unchanged. -/
def optimizeCompareOrdFn (bf : BFunction) : BFunction :=
  match compareOrdCandidate bf with
  | some c =>
      let pad : List BInstr :=
        [ .matchBranch c.ord c.pat1 2 4
        , .drop c.ord
        , .jump 7
        , .matchBranch c.ord c.pat2 5 6
        , .drop c.ord
        , .drop c.ord ]
      { bf with code := .compareOrdBranch c.left c.right 7 6 5 :: (pad ++ c.rest) }
  | none => bf

def canOptimizeCompareOrd (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Fuses eligible 3-way `PrimitiveCompare` + `Ordering` match sequences across
`bp` (`#1849`). -/
def optimizeCompareOrd (bp : BProgram) : BProgram :=
  if canOptimizeCompareOrd bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeCompareOrdFn bf) }
  else bp

theorem optimizeCompareOrd_shell (bp : BProgram) :
    (optimizeCompareOrd bp).shell = bp.shell := by
  unfold optimizeCompareOrd
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeCompareOrdFn
    cases compareOrdCandidate bf <;> rfl
  · rfl

theorem optimizeCompareOrd_globals (bp : BProgram) :
    (optimizeCompareOrd bp).globals = bp.globals := by
  unfold optimizeCompareOrd; split <;> rfl

theorem optimizeCompareOrd_dictPool (bp : BProgram) :
    (optimizeCompareOrd bp).dictPool = bp.dictPool := by
  unfold optimizeCompareOrd; split <;> rfl

theorem optimizeCompareOrd_directFunctions (bp : BProgram) :
    (optimizeCompareOrd bp).directFunctions = bp.directFunctions := by
  unfold optimizeCompareOrd; split <;> rfl

theorem getFunction_optimizeCompareOrd {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) (code : CodeId) :
    (optimizeCompareOrd bp).getFunction code =
      (bp.getFunction code).map optimizeCompareOrdFn := by
  simp only [optimizeCompareOrd, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeCompareOrd (bp : BProgram) (c : CodeId) :
    (optimizeCompareOrd bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeCompareOrd_directFunctions]

theorem directInstrAt_none_of_getFunction_co {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeCompareOrd at hcan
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

theorem compareOrdCandidate_spec {bf : BFunction} {cand : CompareOrdCand}
    (hc : compareOrdCandidate bf = some cand) :
    bf.code = .intrinsic cand.ord (.pure cand.id) [cand.left, cand.right]
      :: .matchBranch cand.ord cand.pat1 2 4
      :: .drop cand.ord
      :: .jump 7
      :: .matchBranch cand.ord cand.pat2 5 6
      :: .drop cand.ord
      :: .drop cand.ord
      :: cand.rest ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true ∧
    codeAvoidsPc cand.rest 4 = true ∧
    codeAvoidsPc cand.rest 5 = true ∧
    codeAvoidsPc cand.rest 6 = true := by
  unfold compareOrdCandidate at hc
  split at hc
  · rename_i ord₀ id₀ l₀ r₀ om1 p1 od1 om2 p2 od2 od3 rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨heq, ha1, ha2, ha3, ha4, ha5, ha6⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..6` of a fused `CompareOrdBranch` site in `bp`. -/
def IsCompareOrdMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 6) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ compareOrdCandidate bf = some cand

theorem not_compareOrdMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsCompareOrdMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeCompareOrd` -/

theorem scalarArmNum_optimizeCompareOrdFn (bf : BFunction) :
    scalarArmNum (optimizeCompareOrdFn bf) = scalarArmNum bf := by
  unfold optimizeCompareOrdFn
  cases h : compareOrdCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := compareOrdCandidate_spec h
      unfold scalarArmNum; dsimp only; rw [hcode]; try rfl

theorem scalarPerformFast_optimizeCompareOrd {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeCompareOrd bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeCompareOrd hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeCompareOrdFn]

theorem unitMemoArm_optimizeCompareOrdFn (bf : BFunction) :
    unitMemoArm (optimizeCompareOrdFn bf) = unitMemoArm bf := by
  unfold optimizeCompareOrdFn
  cases h : compareOrdCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := compareOrdCandidate_spec h
      unfold unitMemoArm; dsimp only; rw [hcode]; try rfl

theorem unitMemoPerformFast_optimizeCompareOrd {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeCompareOrd bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeCompareOrd hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeCompareOrdFn]

theorem tryBodyForwardOk_optimizeCompareOrdFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeCompareOrdFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeCompareOrdFn
  cases h : compareOrdCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := compareOrdCandidate_spec h
      simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeCompareOrd {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeCompareOrd bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeCompareOrd_shell, optimizeCompareOrd_globals]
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
                · rw [getFunction_optimizeCompareOrd hcan, getFunction_optimizeCompareOrd hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeCompareOrdFn]
                · rfl
  · rfl

theorem directCallFast_optimizeCompareOrd {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeCompareOrd bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeCompareOrd bp).globals = bp.globals := optimizeCompareOrd_globals bp
  have hlu : ((optimizeCompareOrd bp).getFunction code).orElse
        (fun _ => (optimizeCompareOrd bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeCompareOrdFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeCompareOrd hcan, getDirectFunction_optimizeCompareOrd]
  have hisSome : (((optimizeCompareOrd bp).getFunction code).orElse
        (fun _ => (optimizeCompareOrd bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeCompareOrd bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeCompareOrdFn fn).params = fn.params := by
          unfold optimizeCompareOrdFn; cases compareOrdCandidate fn <;> rfl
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

theorem stepInstr_optimizeCompareOrd_eq {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeCompareOrd bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeCompareOrd bp).shell = bp.shell := optimizeCompareOrd_shell bp
  have hglob : (optimizeCompareOrd bp).globals = bp.globals := optimizeCompareOrd_globals bp
  have hpool : (optimizeCompareOrd bp).dictPool = bp.dictPool := optimizeCompareOrd_dictPool bp
  have hfn_some : ∀ c, ((optimizeCompareOrd bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeCompareOrd hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeCompareOrd hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeCompareOrd hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeCompareOrd hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeCompareOrd hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeCompareOrd hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_co {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsCompareOrdMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsCompareOrdMidPc bp) x)) s s := by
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
