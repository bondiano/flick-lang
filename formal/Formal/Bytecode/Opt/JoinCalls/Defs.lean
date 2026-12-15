import Formal.Bytecode.Opt.ScalarizeCall

/-!
# Intra-Frame Join-Call Splicing Definitions (`#1855`)

Recognizes non-tail helper join calls staging a boolean condition across local
temporaries (`[.literal t0 (.bool b), .dup t0 b0, .drop t0, .dup b0 b1, .drop b0,
.dup b1 c0, .drop b1, .call dst joinCode [c0]] ++ rest`) into a branching helper
(`joinCode`: `[.branch 0 1 3, .literal 1 vt, .ret 1, .literal 2 vf, .ret 2]`) and
splices them directly into the caller's bytecode as intra-frame jumps guarded by
`.guardInlined none 7`, eliminating per-call frame allocation while preserving
every index at `pc ≥ 8` and falling back cleanly to `.call` at `pc = 7`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for intra-frame join-call splicing (`#1855`). -/
structure JoinCallCand where
  t0 : Nat
  b : Bool
  b0 : Nat
  b1 : Nat
  c0 : Nat
  dst : Nat
  joinCode : CodeId
  vt : LitVal
  vf : LitVal
  rest : List BInstr

/-- Recognizes a 1-parameter branching join helper
`[.branch 0 1 3, .literal 1 vt, .ret 1, .literal 2 vf, .ret 2]`. -/
def extractJoinHelper (bf : BFunction) : Option (LitVal × LitVal) :=
  if bf.params == 1 then
    match bf.code with
    | [.branch 0 1 3, .literal 1 vt, .ret 1, .literal 2 vf, .ret 2] => some (vt, vf)
    | _ => none
  else none

/-- Recognizes an intra-frame join-call candidate at `pc = 0` of `bf` when
no jump enters interior PCs `1..6`. -/
def joinCallCandidate (bp : BProgram) (bf : BFunction) : Option JoinCallCand :=
  match bf.code with
  | .literal t0 (.bool b) :: .dup t0_r b0 :: .drop t0_d
      :: .dup b0_r b1 :: .drop b0_d
      :: .dup b1_r c0 :: .drop b1_d
      :: .call dst joinCode [c0_u] :: rest =>
      if t0 == t0_r && t0 == t0_d && b0 == b0_r && b0 == b0_d
          && b1 == b1_r && b1 == b1_d && c0 == c0_u
          && b0 != t0 && b1 != b0 && c0 != b1
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 && codeAvoidsPc bf.code 6 then
        match bp.getFunction joinCode >>= extractJoinHelper with
        | some (vt, vf) => some ⟨t0, b, b0, b1, c0, dst, joinCode, vt, vf, rest⟩
        | none => none
      else none
  | _ => none

/-- Rewrites `bf` when `joinCallCandidate bp bf` matches, splicing the branching
join body directly into `pc = 0..6` using `.guardInlined none 7`, `.branch`,
`.literal`, and `.jump 8` with fallback `.call` at `pc = 7`, keeping every index
at `pc ≥ 8` unchanged. -/
def optimizeJoinCallFn (bp : BProgram) (bf : BFunction) : BFunction :=
  match joinCallCandidate bp bf with
  | some c =>
      { bf with code :=
          .literal c.c0 (.bool c.b)
          :: .guardInlined none 7
          :: .branch c.c0 3 5
          :: .literal c.dst c.vt
          :: .jump 8
          :: .literal c.dst c.vf
          :: .jump 8
          :: .call c.dst c.joinCode [c.c0]
          :: c.rest }
  | none => bf

def canOptimizeJoinCalls (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Splices eligible non-recursive branching join calls across `bp` (`#1855`). -/
def optimizeJoinCalls (bp : BProgram) : BProgram :=
  if canOptimizeJoinCalls bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeJoinCallFn bp bf) }
  else bp

theorem optimizeJoinCalls_shell (bp : BProgram) :
    (optimizeJoinCalls bp).shell = bp.shell := by
  unfold optimizeJoinCalls
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeJoinCallFn
    cases joinCallCandidate bp bf <;> rfl
  · rfl

theorem optimizeJoinCalls_globals (bp : BProgram) :
    (optimizeJoinCalls bp).globals = bp.globals := by
  unfold optimizeJoinCalls; split <;> rfl

theorem optimizeJoinCalls_dictPool (bp : BProgram) :
    (optimizeJoinCalls bp).dictPool = bp.dictPool := by
  unfold optimizeJoinCalls; split <;> rfl

theorem optimizeJoinCalls_directFunctions (bp : BProgram) :
    (optimizeJoinCalls bp).directFunctions = bp.directFunctions := by
  unfold optimizeJoinCalls; split <;> rfl

theorem getFunction_optimizeJoinCalls {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) (code : CodeId) :
    (optimizeJoinCalls bp).getFunction code =
      (bp.getFunction code).map (optimizeJoinCallFn bp) := by
  simp only [optimizeJoinCalls, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeJoinCalls (bp : BProgram) (c : CodeId) :
    (optimizeJoinCalls bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeJoinCalls_directFunctions]

theorem directInstrAt_none_of_getFunction {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeJoinCalls at hcan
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

theorem extractJoinHelper_spec {bf : BFunction} {vt vf : LitVal}
    (h : extractJoinHelper bf = some (vt, vf)) :
    bf.params = 1 ∧
    bf.code = [.branch 0 1 3, .literal 1 vt, .ret 1, .literal 2 vf, .ret 2] := by
  unfold extractJoinHelper at h
  split at h
  · rename_i hp
    split at h
    · rename_i hcode
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨beq_iff_eq.mp hp, hcode⟩
    · nomatch h
  · nomatch h

theorem joinCallCandidate_spec {bp : BProgram} {bf : BFunction} {cand : JoinCallCand}
    (hc : joinCallCandidate bp bf = some cand) :
    bf.code = .literal cand.t0 (.bool cand.b)
      :: .dup cand.t0 cand.b0
      :: .drop cand.t0
      :: .dup cand.b0 cand.b1
      :: .drop cand.b0
      :: .dup cand.b1 cand.c0
      :: .drop cand.b1
      :: .call cand.dst cand.joinCode [cand.c0]
      :: cand.rest ∧
    cand.b0 ≠ cand.t0 ∧
    cand.b1 ≠ cand.b0 ∧
    cand.c0 ≠ cand.b1 ∧
    (∃ joinFn, bp.getFunction cand.joinCode = some joinFn ∧
      joinFn.params = 1 ∧
      joinFn.code = [.branch 0 1 3,
        .literal 1 cand.vt, .ret 1, .literal 2 cand.vf, .ret 2]) ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true ∧
    codeAvoidsPc bf.code 6 = true := by
  unfold joinCallCandidate at hc
  split at hc
  · rename_i t0₀ b₀ t0_r b0₀ t0_d b0_r b1₀ b0_d b1_r c0₀ b1_d dst₀ jCode c0_u rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne0⟩, hne1⟩, hne2⟩,
        ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩
      cases hjoin : bp.getFunction jCode with
      | none => simp [hjoin] at hc
      | some jFn =>
          cases hex : extractJoinHelper jFn with
          | none => simp [hjoin, hex] at hc
          | some p =>
              rcases p with ⟨vt₀, vf₀⟩
              simp [hjoin, hex] at hc
              subst hc
              obtain ⟨hjp, hjc⟩ := extractJoinHelper_spec hex
              exact ⟨heq, hne0, hne1, hne2, ⟨jFn, hjoin, hjp, hjc⟩,
                ha1, ha2, ha3, ha4, ha5, ha6⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..6` of a spliced join site in `bp`. -/
def IsJoinCallMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 6) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ joinCallCandidate bp bf = some cand

theorem not_joinCallMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsJoinCallMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

/-! ### Preservation of earlier preparation helper lookups under `optimizeJoinCalls` -/

theorem scalarArmNum_optimizeJoinCallFn (bp : BProgram) (bf : BFunction) :
    scalarArmNum (optimizeJoinCallFn bp bf) = scalarArmNum bf := by
  unfold optimizeJoinCallFn
  cases h : joinCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := joinCallCandidate_spec h
      unfold scalarArmNum; dsimp only; rw [hcode]; try rfl

theorem scalarPerformFast_optimizeJoinCalls {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeJoinCalls bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeJoinCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeJoinCallFn]

theorem unitMemoArm_optimizeJoinCallFn (bp : BProgram) (bf : BFunction) :
    unitMemoArm (optimizeJoinCallFn bp bf) = unitMemoArm bf := by
  unfold optimizeJoinCallFn
  cases h : joinCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := joinCallCandidate_spec h
      unfold unitMemoArm; dsimp only; rw [hcode]; try rfl

theorem unitMemoPerformFast_optimizeJoinCalls {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeJoinCalls bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeJoinCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeJoinCallFn]

theorem tryBodyForwardOk_optimizeJoinCallFn (bp : BProgram) (bf : BFunction) (calleeCode : CodeId) :
    tryBodyForwardOk (optimizeJoinCallFn bp bf) calleeCode = tryBodyForwardOk bf calleeCode := by
  unfold optimizeJoinCallFn
  cases h : joinCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := joinCallCandidate_spec h
      unfold tryBodyForwardOk; dsimp only; rw [hcode]; rfl

theorem tryCallFast_optimizeJoinCalls {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeJoinCalls bp) sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest dst bodyCode calleeCode prependSelf
        guardGlobals args selCode selCaptures hitPc := by
  unfold tryCallFast
  rw [optimizeJoinCalls_shell, optimizeJoinCalls_globals]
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
                · rw [getFunction_optimizeJoinCalls hcan, getFunction_optimizeJoinCalls hcan]
                  cases bp.getFunction bodyCode with
                  | none => rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeJoinCallFn]
                · rfl
  · rfl

theorem directCallFast_optimizeJoinCalls {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dsts : List Nat) (code : CodeId)
    (args : List Nat) (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool) :
    directCallFast (optimizeJoinCalls bp) sBase f rest dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest dsts code args guardGlobals hitPc isTail := by
  have hglob : (optimizeJoinCalls bp).globals = bp.globals := optimizeJoinCalls_globals bp
  have hlu : ((optimizeJoinCalls bp).getFunction code).orElse
        (fun _ => (optimizeJoinCalls bp).getDirectFunction code) =
      ((bp.getFunction code).map (optimizeJoinCallFn bp)).orElse
        (fun _ => bp.getDirectFunction code) := by
    rw [getFunction_optimizeJoinCalls hcan, getDirectFunction_optimizeJoinCalls]
  have hisSome : (((optimizeJoinCalls bp).getFunction code).orElse
        (fun _ => (optimizeJoinCalls bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hlu]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeJoinCalls bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hlu]
    cases bp.getFunction code with
    | some fn =>
        have hpr : (optimizeJoinCallFn bp fn).params = fn.params := by
          unfold optimizeJoinCallFn; cases joinCallCandidate bp fn <;> rfl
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

theorem stepInstr_optimizeJoinCalls_eq {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true)
    (s : State) (f : Frame) (rest : List Frame) (i : BInstr) :
    stepInstr (optimizeJoinCalls bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeJoinCalls bp).shell = bp.shell := optimizeJoinCalls_shell bp
  have hglob : (optimizeJoinCalls bp).globals = bp.globals := optimizeJoinCalls_globals bp
  have hpool : (optimizeJoinCalls bp).dictPool = bp.dictPool := optimizeJoinCalls_dictPool bp
  have hfn_some : ∀ c, ((optimizeJoinCalls bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeJoinCalls hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeJoinCalls hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeJoinCalls hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeJoinCalls hcan]
  | callDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeJoinCalls hcan]
  | tailCallDirect dsts code args guardGlobals hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeJoinCalls hcan]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_jc {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsJoinCallMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsJoinCallMidPc bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
