import Formal.Bytecode.Opt.SeqNext

/-!
# Fused Canonical Primitive-Key `HashMap.get` + `Option` Match Definitions (`#2116`)

Recognizes `Hamt.PrimGet` (`.intrinsic opt (.pure id) [key, map]`) immediately
followed by an `Option` match (`.matchBranch opt pat 2 4`, `.drop opt`,
optional `.literal v .unit`, `.jump 5`) at `pc = 0..4` when `rest` (`pc ≥ 5`)
never jumps into `1..4`, and rewrites `pc = 0` to
`.hamtGetBranch dst key map 5 4 0` while preserving every index at `pc ≥ 5`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for fused `HashMap.get` + `Option` match rewriting (`#2116`). -/
structure HamtGetCand where
  opt : Nat
  id : Nat
  key : Nat
  map : Nat
  pat : Nat
  dst : Option Nat
  rest : List BInstr

/-- Recognizes a fused `HashMap.get` + `Option` match candidate at `pc = 0..4`
of `bf` when no instruction in `rest` (`pc ≥ 5`) jumps into `1..4`. -/
def hamtGetCandidate (bf : BFunction) : Option HamtGetCand :=
  match bf.code with
  | .intrinsic opt (.pure id) [key, map]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .jump 5
      :: .drop opt_n
      :: rest =>
      if opt == opt_m && opt == opt_d && opt == opt_n
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, key, map, pat, none, rest⟩
      else none
  | .intrinsic opt (.pure id) [key, map]
      :: .matchBranch opt_m pat 2 4
      :: .drop opt_d
      :: .literal v .unit
      :: .jump 5
      :: rest =>
      if opt == opt_m && opt == opt_d
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2
          && codeAvoidsPc rest 3 && codeAvoidsPc rest 4 then
        some ⟨opt, id, key, map, pat, some v, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `hamtGetCandidate bf` matches, replacing `pc = 0` with
`.hamtGetBranch c.dst c.key c.map 5 4 0` while keeping every index at `pc ≥ 5`
unchanged. -/
def optimizeHamtGetFn (bf : BFunction) : BFunction :=
  match hamtGetCandidate bf with
  | some c =>
      let pad := match c.dst with
        | none => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .jump 5, .drop c.opt]
        | some v => [.matchBranch c.opt c.pat 2 4, .drop c.opt, .literal v .unit, .jump 5]
      { bf with code := .hamtGetBranch c.dst c.key c.map 5 4 0 :: (pad ++ c.rest) }
  | none => bf

def canOptimizeHamtGet (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Fuses eligible `HashMap.get` + `Option` match sequences across `bp` (`#2116`). -/
def optimizeHamtGet (bp : BProgram) : BProgram :=
  if canOptimizeHamtGet bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeHamtGetFn bf) }
  else bp

theorem optimizeHamtGet_shell (bp : BProgram) :
    (optimizeHamtGet bp).shell = bp.shell := by
  unfold optimizeHamtGet
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeHamtGetFn
    cases hamtGetCandidate bf <;> rfl
  · rfl

theorem optimizeHamtGet_globals (bp : BProgram) :
    (optimizeHamtGet bp).globals = bp.globals := by
  unfold optimizeHamtGet; split <;> rfl

theorem optimizeHamtGet_dictPool (bp : BProgram) :
    (optimizeHamtGet bp).dictPool = bp.dictPool := by
  unfold optimizeHamtGet; split <;> rfl

theorem optimizeHamtGet_directFunctions (bp : BProgram) :
    (optimizeHamtGet bp).directFunctions = bp.directFunctions := by
  unfold optimizeHamtGet; split <;> rfl

theorem getFunction_optimizeHamtGet {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) (code : CodeId) :
    (optimizeHamtGet bp).getFunction code =
      (bp.getFunction code).map optimizeHamtGetFn := by
  simp only [optimizeHamtGet, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeHamtGet (bp : BProgram) (c : CodeId) :
    (optimizeHamtGet bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeHamtGet_directFunctions]

theorem directInstrAt_none_of_getFunction_hg {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeHamtGet at hcan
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

theorem hamtGetCandidate_spec {bf : BFunction} {cand : HamtGetCand}
    (hc : hamtGetCandidate bf = some cand) :
    ((cand.dst = none ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.key, cand.map]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .jump 5
        :: .drop cand.opt
        :: cand.rest) ∨
     (∃ v, cand.dst = some v ∧
      bf.code = .intrinsic cand.opt (.pure cand.id) [cand.key, cand.map]
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .literal v .unit
        :: .jump 5
        :: cand.rest)) ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true ∧
    codeAvoidsPc cand.rest 4 = true := by
  unfold hamtGetCandidate at hc
  split at hc
  · rename_i opt₀ id₀ key₀ map₀ opt_m pat₀ opt_d opt_n rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inl ⟨rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · rename_i opt₀ id₀ key₀ map₀ opt_m pat₀ opt_d v₀ rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨rfl, rfl⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨Or.inr ⟨v₀, rfl, heq⟩, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..4` of a fused `HashMap.get` site in `bp`. -/
def IsHamtGetMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 4) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ hamtGetCandidate bf = some cand

theorem not_hamtGetMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsHamtGetMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeHamtGet` -/

theorem scalarArmNum_optimizeHamtGetFn (bf : BFunction) :
    scalarArmNum (optimizeHamtGetFn bf) = scalarArmNum bf := by
  unfold optimizeHamtGetFn
  cases h : hamtGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := hamtGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold scalarArmNum; dsimp only; rw [hcode]; try rfl)

theorem scalarPerformFast_optimizeHamtGet {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeHamtGet bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeHamtGet hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeHamtGetFn]

theorem unitMemoArm_optimizeHamtGetFn (bf : BFunction) :
    unitMemoArm (optimizeHamtGetFn bf) = unitMemoArm bf := by
  unfold optimizeHamtGetFn
  cases h : hamtGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := hamtGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        (unfold unitMemoArm; dsimp only; rw [hcode]; try rfl)

theorem unitMemoPerformFast_optimizeHamtGet {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeHamtGet bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeHamtGet hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeHamtGetFn]

theorem tryBodyForwardOk_optimizeHamtGetFn (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeHamtGetFn bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeHamtGetFn
  cases h : hamtGetCandidate bf with
  | none => rfl
  | some c =>
      obtain ⟨hcases, _⟩ := hamtGetCandidate_spec h
      rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
        simp [tryBodyForwardOk, hcode]

theorem tryCallFast_optimizeHamtGet {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeHamtGet bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeHamtGet_shell, optimizeHamtGet_globals]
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
                · rw [getFunction_optimizeHamtGet hcan, getFunction_optimizeHamtGet hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeHamtGetFn]
                · rfl
  · rfl

theorem directCallFast_optimizeHamtGet {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeHamtGet bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeHamtGet bp).globals = bp.globals := optimizeHamtGet_globals bp
  have hlu : ((optimizeHamtGet bp).getFunction code).orElse
        (fun _ => (optimizeHamtGet bp).getDirectFunction code) =
      ((bp.getFunction code).map optimizeHamtGetFn).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeHamtGet hcan, getDirectFunction_optimizeHamtGet]
  have hisSome : (((optimizeHamtGet bp).getFunction code).orElse
        (fun _ => (optimizeHamtGet bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeHamtGet bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeHamtGetFn fn).params = fn.params := by
          unfold optimizeHamtGetFn; cases hamtGetCandidate fn <;> rfl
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

theorem stepInstr_optimizeHamtGet_eq {bp : BProgram}
    (hcan : canOptimizeHamtGet bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeHamtGet bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeHamtGet bp).shell = bp.shell := optimizeHamtGet_shell bp
  have hglob : (optimizeHamtGet bp).globals = bp.globals := optimizeHamtGet_globals bp
  have hpool : (optimizeHamtGet bp).dictPool = bp.dictPool := optimizeHamtGet_dictPool bp
  have hfn_some : ∀ c, ((optimizeHamtGet bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeHamtGet hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeHamtGet hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeHamtGet hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeHamtGet hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeHamtGet hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeHamtGet hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_hg {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsHamtGetMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp'
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsHamtGetMidPc bp) x)) s s := by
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
