import Formal.Bytecode.Opt.SeqNext

/-!
# Multi-Way Tagged Constructor Switch Definitions (`#2250`)

Recognizes a linear chain of disjoint tagged constructor `.matchBranch` tests
on the same scrutinee slot (`.matchBranch obj pat1 t1 1`,
`.matchBranch obj pat2 t2 defPc`) at `pc = 0..1` when neither target nor `rest`
(`pc ≥ 2`) jumps into `1`, and rewrites `pc = 0` to
`.switchTag obj [(pat1, 0, 0, t1), (pat2, 0, 0, t2)] defPc` while preserving
every index at `pc ≥ 2`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for multi-way tagged constructor switch rewriting (`#2250`). -/
structure SwitchTagCand where
  obj : Nat
  pat1 : Nat
  t1 : Nat
  pat2 : Nat
  t2 : Nat
  defPc : Nat
  rest : List BInstr

/-- Recognizes a 2-arm tagged constructor `matchBranch` chain on the same
scrutinee slot at `pc = 0..1` of `bf` when no target or instruction in `rest`
(`pc ≥ 2`) jumps into interior `pc = 1`. -/
def switchTagCandidate (bf : BFunction) : Option SwitchTagCand :=
  match bf.code with
  | .matchBranch obj pat1 t1 1
      :: .matchBranch obj2 pat2 t2 defPc
      :: rest =>
      if obj == obj2
          && t1 != 1 && t2 != 1 && defPc != 1
          && codeAvoidsPc rest 1 then
        some ⟨obj, pat1, t1, pat2, t2, defPc, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `switchTagCandidate bf` matches, replacing `pc = 0` with
`.switchTag c.obj [(c.pat1, 0, 0, c.t1), (c.pat2, 0, 0, c.t2)] c.defPc` while
keeping every index at `pc ≥ 2` unchanged. -/
def optimizeSwitchTagFn (bf : BFunction) : BFunction :=
  match switchTagCandidate bf with
  | some c =>
      { bf with
        code :=
          .switchTag c.obj [(c.pat1, 0, 0, c.t1), (c.pat2, 0, 0, c.t2)] c.defPc
            :: .matchBranch c.obj c.pat2 c.t2 c.defPc
            :: c.rest }
  | none => bf

def canOptimizeSwitchTag (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Folds eligible tagged constructor `MatchBranch` chains into `SwitchTag`
across `bp` (`#2250`). -/
def optimizeSwitchTag (bp : BProgram) : BProgram :=
  if canOptimizeSwitchTag bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeSwitchTagFn bf) }
  else bp

theorem optimizeSwitchTag_shell (bp : BProgram) :
    (optimizeSwitchTag bp).shell = bp.shell := by
  unfold optimizeSwitchTag
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeSwitchTagFn
    cases switchTagCandidate bf <;> rfl
  · rfl

theorem optimizeSwitchTag_globals (bp : BProgram) :
    (optimizeSwitchTag bp).globals = bp.globals := by
  unfold optimizeSwitchTag; split <;> rfl

theorem optimizeSwitchTag_dictPool (bp : BProgram) :
    (optimizeSwitchTag bp).dictPool = bp.dictPool := by
  unfold optimizeSwitchTag; split <;> rfl

theorem optimizeSwitchTag_directFunctions (bp : BProgram) :
    (optimizeSwitchTag bp).directFunctions = bp.directFunctions := by
  unfold optimizeSwitchTag; split <;> rfl

theorem getFunction_optimizeSwitchTag {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) (code : CodeId) :
    (optimizeSwitchTag bp).getFunction code =
      (bp.getFunction code).map optimizeSwitchTagFn := by
  simp only [optimizeSwitchTag, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeSwitchTag (bp : BProgram) (c : CodeId) :
    (optimizeSwitchTag bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeSwitchTag_directFunctions]

theorem directInstrAt_none_of_getFunction_st {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeSwitchTag at hcan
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

theorem switchTagCandidate_spec {bf : BFunction} {cand : SwitchTagCand}
    (hc : switchTagCandidate bf = some cand) :
    bf.code = .matchBranch cand.obj cand.pat1 cand.t1 1
      :: .matchBranch cand.obj cand.pat2 cand.t2 cand.defPc
      :: cand.rest ∧
    cand.t1 ≠ 1 ∧ cand.t2 ≠ 1 ∧ cand.defPc ≠ 1 ∧
    codeAvoidsPc cand.rest 1 = true := by
  unfold switchTagCandidate at hc
  split at hc
  · rename_i obj₀ pat1₀ t1₀ obj2₀ pat2₀ t2₀ def₀ rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨rfl, ht1⟩, ht2⟩, hdef⟩, ha1⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨heq, ht1, ht2, hdef, ha1⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is the interior PC `1` of a folded `SwitchTag` site in `bp`. -/
def IsSwitchTagMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  pc = 1 ∧ ∃ bf cand, bp.getFunction code = some bf ∧ switchTagCandidate bf = some cand

theorem not_switchTagMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsSwitchTagMidPc bp c 0 := by
  rintro ⟨h, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeSwitchTag` -/

theorem scalarArmNum_optimizeSwitchTagFn (bf : BFunction) :
    scalarArmNum (optimizeSwitchTagFn bf) = scalarArmNum bf := by
  unfold optimizeSwitchTagFn
  cases h : switchTagCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := switchTagCandidate_spec h
      unfold scalarArmNum; dsimp only; rw [hcode]; try rfl

theorem scalarPerformFast_optimizeSwitchTag {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeSwitchTag bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeSwitchTag hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeSwitchTagFn]

theorem unitMemoArm_optimizeSwitchTagFn (bf : BFunction) :
    unitMemoArm (optimizeSwitchTagFn bf) = unitMemoArm bf := by
  unfold optimizeSwitchTagFn
  cases h : switchTagCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := switchTagCandidate_spec h
      unfold unitMemoArm; dsimp only; rw [hcode]; try rfl

theorem unitMemoPerformFast_optimizeSwitchTag {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeSwitchTag bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeSwitchTag hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeSwitchTagFn]

theorem tryBodyForwardOk_optimizeSwitchTagFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeSwitchTagFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeSwitchTagFn
  cases h : switchTagCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := switchTagCandidate_spec h
      simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeSwitchTag {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeSwitchTag bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeSwitchTag_shell, optimizeSwitchTag_globals]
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
                · rw [getFunction_optimizeSwitchTag hcan, getFunction_optimizeSwitchTag hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeSwitchTagFn]
                · rfl
  · rfl

theorem directCallFast_optimizeSwitchTag {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeSwitchTag bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeSwitchTag bp).globals = bp.globals := optimizeSwitchTag_globals bp
  have hlu : ((optimizeSwitchTag bp).getFunction code).orElse
        (fun _ => (optimizeSwitchTag bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeSwitchTagFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeSwitchTag hcan, getDirectFunction_optimizeSwitchTag]
  have hisSome : (((optimizeSwitchTag bp).getFunction code).orElse
        (fun _ => (optimizeSwitchTag bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeSwitchTag bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeSwitchTagFn fn).params = fn.params := by
          unfold optimizeSwitchTagFn; cases switchTagCandidate fn <;> rfl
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

theorem stepInstr_optimizeSwitchTag_eq {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeSwitchTag bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeSwitchTag bp).shell = bp.shell := optimizeSwitchTag_shell bp
  have hglob : (optimizeSwitchTag bp).globals = bp.globals := optimizeSwitchTag_globals bp
  have hpool : (optimizeSwitchTag bp).dictPool = bp.dictPool := optimizeSwitchTag_dictPool bp
  have hfn_some : ∀ c, ((optimizeSwitchTag bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeSwitchTag hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeSwitchTag hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeSwitchTag hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeSwitchTag hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeSwitchTag hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeSwitchTag hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_st {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsSwitchTagMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsSwitchTagMidPc bp) x)) s s := by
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
