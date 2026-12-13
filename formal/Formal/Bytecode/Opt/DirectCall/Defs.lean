import Formal.Bytecode.Opt.TryUnitArm

/-!
# Direct Multi-Argument Call & Tail-Call Lowering Definitions (`#1819`)

Recognizes saturated multi-argument calls and tail calls through 2-argument
forwarding wrappers (`wrapCode`: `[.tailCall 2 implCode [0, 1], .ret 2]`) and
lowers them to guarded `BInstr.callDirect` / `BInstr.tailCallDirect` targeting
`implCode` directly (with exact fallback at `pc = 5..6` and zero wrapper frame
allocation, plus in-place tail-frame reuse on `tailCallDirect`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for lowering a saturated 2-argument call or tail call
through a forwarding wrapper `wrapCode` directly to `implCode`. -/
structure DirectCallCand where
  t0 : Nat
  v0 : LitVal
  a0 : Nat
  t1 : Nat
  v1 : LitVal
  a1 : Nat
  dst : Nat
  wrapCode : CodeId
  implCode : CodeId
  isTail : Bool
  rest : List BInstr

/-- Recognizes a 2-parameter forwarding wrapper `[.tailCall 2 implCode [0, 1], .ret 2]`. -/
def extractDirectWrapper (bf : BFunction) : Option CodeId :=
  if bf.params == 2 then
    match bf.code with
    | [.tailCall 2 implCode [0, 1], .ret 2] => some implCode
    | _ => none
  else none

/-- Recognizes a guarded direct-call (`isTail = false`) or direct tail-call
(`isTail = true`) candidate in `bf` when no jump enters interior PCs `1..6`. -/
def directCallCandidate (bp : BProgram) (bf : BFunction) : Option DirectCallCand :=
  match bf.code with
  | .literal t0 v0 :: .dup t0_r a0 :: .drop t0_d
      :: .literal t1 v1 :: .dup t1_r a1 :: .drop t1_d
      :: .call dst wrapCode [a0_u, a1_u] :: rest =>
      if t0 == t0_r && t0 == t0_d && t1 == t1_r && t1 == t1_d
          && a0 == a0_u && a1 == a1_u
          && a0 != t0 && a1 != t1 && a1 != a0
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 && codeAvoidsPc bf.code 6 then
        match bp.getFunction wrapCode >>= extractDirectWrapper with
        | some implCode =>
            match bp.getFunction implCode with
            | some implFn =>
                if implFn.params == 2 then
                  some ⟨t0, v0, a0, t1, v1, a1, dst, wrapCode, implCode, false, rest⟩
                else none
            | none => none
        | none => none
      else none
  | .literal t0 v0 :: .dup t0_r a0 :: .drop t0_d
      :: .literal t1 v1 :: .dup t1_r a1 :: .drop t1_d
      :: .tailCall dst wrapCode [a0_u, a1_u] :: rest =>
      if t0 == t0_r && t0 == t0_d && t1 == t1_r && t1 == t1_d
          && a0 == a0_u && a1 == a1_u
          && a0 != t0 && a1 != t1 && a1 != a0
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 && codeAvoidsPc bf.code 6 then
        match bp.getFunction wrapCode >>= extractDirectWrapper with
        | some implCode =>
            match bp.getFunction implCode with
            | some implFn =>
                if implFn.params == 2 then
                  some ⟨t0, v0, a0, t1, v1, a1, dst, wrapCode, implCode, true, rest⟩
                else none
            | none => none
        | none => none
      else none
  | _ => none

/-- Rewrites `bf` when `directCallCandidate bp bf` matches, replacing the
wrapper call with guarded `.callDirect` / `.tailCallDirect ... 7` and keeping
the original `.call` / `.tailCall` + `.jump 7` at `pc = 5..6` as fallback,
preserving code length and indices at `pc ≥ 7`. -/
def optimizeDirectCallFn (bp : BProgram) (bf : BFunction) : BFunction :=
  match directCallCandidate bp bf with
  | some c =>
      let directOp :=
        if c.isTail then
          BInstr.tailCallDirect [c.dst] c.implCode [c.a0, c.a1] [] 7
        else
          BInstr.callDirect [c.dst] c.implCode [c.a0, c.a1] [] 7
      let fallbackOp :=
        if c.isTail then
          BInstr.tailCall c.dst c.wrapCode [c.a0, c.a1]
        else
          BInstr.call c.dst c.wrapCode [c.a0, c.a1]
      { bf with code :=
          .literal c.t0 c.v0
          :: .move c.a0 c.t0
          :: .literal c.t1 c.v1
          :: .move c.a1 c.t1
          :: directOp
          :: fallbackOp
          :: .jump 7
          :: c.rest }
  | none => bf

def isPreDirectCall : BInstr → Bool
  | .callDirect .. | .tailCallDirect .. | .returnMulti .. => false
  | _ => true

def canOptimizeDirectCalls (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreDirectCall)

/-- Lowers eligible multi-argument wrapper calls and tail calls across `bp` to
guarded `BInstr.callDirect` / `BInstr.tailCallDirect` instructions (`#1819`). -/
def optimizeDirectCalls (bp : BProgram) : BProgram :=
  if canOptimizeDirectCalls bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeDirectCallFn bp bf) }
  else bp

theorem optimizeDirectCalls_shell (bp : BProgram) :
    (optimizeDirectCalls bp).shell = bp.shell := by
  unfold optimizeDirectCalls
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeDirectCallFn
    cases directCallCandidate bp bf <;> rfl
  · rfl

theorem optimizeDirectCalls_globals (bp : BProgram) :
    (optimizeDirectCalls bp).globals = bp.globals := by
  unfold optimizeDirectCalls; split <;> rfl

theorem optimizeDirectCalls_dictPool (bp : BProgram) :
    (optimizeDirectCalls bp).dictPool = bp.dictPool := by
  unfold optimizeDirectCalls; split <;> rfl

theorem getFunction_optimizeDirectCalls {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true) (code : CodeId) :
    (optimizeDirectCalls bp).getFunction code =
      (bp.getFunction code).map (optimizeDirectCallFn bp) := by
  simp only [optimizeDirectCalls, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem extractDirectWrapper_spec {bf : BFunction} {implCode : CodeId}
    (h : extractDirectWrapper bf = some implCode) :
    bf.params = 2 ∧ bf.code = [.tailCall 2 implCode [0, 1], .ret 2] := by
  unfold extractDirectWrapper at h
  split at h
  · rename_i hp
    have hp2 : bf.params = 2 := by simpa using hp
    split at h
    · rename_i implC hcode
      injection h with hEq; subst hEq
      exact ⟨hp2, hcode⟩
    · nomatch h
  · nomatch h

theorem directCallCandidate_spec {bp : BProgram} {bf : BFunction} {cand : DirectCallCand}
    (hc : directCallCandidate bp bf = some cand) :
    bf.code =
      .literal cand.t0 cand.v0 :: .dup cand.t0 cand.a0 :: .drop cand.t0
      :: .literal cand.t1 cand.v1 :: .dup cand.t1 cand.a1 :: .drop cand.t1
      :: (if cand.isTail then .tailCall cand.dst cand.wrapCode [cand.a0, cand.a1]
          else .call cand.dst cand.wrapCode [cand.a0, cand.a1])
      :: cand.rest ∧
    cand.a0 ≠ cand.t0 ∧
    cand.a1 ≠ cand.t1 ∧
    cand.a1 ≠ cand.a0 ∧
    (∃ wrapFn, bp.getFunction cand.wrapCode = some wrapFn ∧
      wrapFn.params = 2 ∧
      wrapFn.code = [.tailCall 2 cand.implCode [0, 1], .ret 2]) ∧
    (∃ implFn, bp.getFunction cand.implCode = some implFn ∧ implFn.params = 2) ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true ∧
    codeAvoidsPc bf.code 6 = true := by
  unfold directCallCandidate at hc
  split at hc
  · rename_i t0 v0 t0_r a0 t0_d t1 v1 t1_r a1 t1_d dst wrapCode a0_u a1_u rest hcode
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne0⟩, hne1⟩, hne01⟩,
          ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩
      cases hwb : bp.getFunction wrapCode with
      | none => rw [hwb] at hc; nomatch hc
      | some wrapFn =>
          rw [hwb] at hc; simp only [Bind.bind, Option.bind] at hc
          cases hex : extractDirectWrapper wrapFn with
          | none => rw [hex] at hc; nomatch hc
          | some implCode =>
              rw [hex] at hc; dsimp only at hc
              cases him : bp.getFunction implCode with
              | none => rw [him] at hc; nomatch hc
              | some implFn =>
                  rw [him] at hc; dsimp only at hc
                  split at hc
                  · rename_i hp
                    have hp2 : implFn.params = 2 := by simpa using hp
                    injection hc with hEq; subst hEq
                    obtain ⟨hwp, hwc⟩ := extractDirectWrapper_spec hex
                    exact ⟨hcode, hne0, hne1, hne01, ⟨wrapFn, hwb, hwp, hwc⟩,
                           ⟨implFn, him, hp2⟩, ha1, ha2, ha3, ha4, ha5, ha6⟩
                  · nomatch hc
    · nomatch hc
  · rename_i t0 v0 t0_r a0 t0_d t1 v1 t1_r a1 t1_d dst wrapCode a0_u a1_u rest hcode
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne0⟩, hne1⟩, hne01⟩,
          ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩
      cases hwb : bp.getFunction wrapCode with
      | none => rw [hwb] at hc; nomatch hc
      | some wrapFn =>
          rw [hwb] at hc; simp only [Bind.bind, Option.bind] at hc
          cases hex : extractDirectWrapper wrapFn with
          | none => rw [hex] at hc; nomatch hc
          | some implCode =>
              rw [hex] at hc; dsimp only at hc
              cases him : bp.getFunction implCode with
              | none => rw [him] at hc; nomatch hc
              | some implFn =>
                  rw [him] at hc; dsimp only at hc
                  split at hc
                  · rename_i hp
                    have hp2 : implFn.params = 2 := by simpa using hp
                    injection hc with hEq; subst hEq
                    obtain ⟨hwp, hwc⟩ := extractDirectWrapper_spec hex
                    exact ⟨hcode, hne0, hne1, hne01, ⟨wrapFn, hwb, hwp, hwc⟩,
                           ⟨implFn, him, hp2⟩, ha1, ha2, ha3, ha4, ha5, ha6⟩
                  · nomatch hc
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..6` of a rewritten direct-call site. -/
def IsDirectCallMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ directCallCandidate bp bf = some cand

theorem not_directCallMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsDirectCallMidPc bp c 0 := by
  rintro ⟨h, _⟩; omega

theorem optimizeDirectCallFn_of_pc_ge_7 (bp : BProgram) (bf : BFunction) {pc : Nat} (hpc : 7 ≤ pc) :
    (optimizeDirectCallFn bp bf).code[pc]? = bf.code[pc]? := by
  unfold optimizeDirectCallFn
  cases hcand : directCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := directCallCandidate_spec hcand
      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 7 := ⟨pc - 7, by omega⟩
      rw [hcode]; rfl

theorem scalarArmNum_optimizeDirectCallFn (bp : BProgram) (bf : BFunction) :
    scalarArmNum (optimizeDirectCallFn bp bf) = scalarArmNum bf := by
  unfold optimizeDirectCallFn
  cases hcand : directCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := directCallCandidate_spec hcand
      unfold scalarArmNum
      dsimp only
      rw [hcode]

theorem unitMemoArm_optimizeDirectCallFn (bp : BProgram) (bf : BFunction) :
    unitMemoArm (optimizeDirectCallFn bp bf) = unitMemoArm bf := by
  unfold optimizeDirectCallFn
  cases hcand : directCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := directCallCandidate_spec hcand
      unfold unitMemoArm
      simp [hcode]

theorem tryBodyForwardOk_optimizeDirectCallFn (bp : BProgram) (bf : BFunction) (callee : CodeId) :
    tryBodyForwardOk (optimizeDirectCallFn bp bf) callee = tryBodyForwardOk bf callee := by
  unfold optimizeDirectCallFn
  cases hcand : directCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := directCallCandidate_spec hcand
      unfold tryBodyForwardOk
      simp [hcode]

theorem scalarPerformFast_optimizeDirectCalls {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeDirectCalls bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeDirectCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeDirectCallFn]

theorem unitMemoPerformFast_optimizeDirectCalls {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeDirectCalls bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeDirectCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeDirectCallFn]

theorem tryCallFast_optimizeDirectCalls {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeDirectCalls bp) sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc := by
  have hsh : (optimizeDirectCalls bp).shell = bp.shell := optimizeDirectCalls_shell bp
  have hglob : (optimizeDirectCalls bp).globals = bp.globals := optimizeDirectCalls_globals bp
  unfold tryCallFast
  simp only [hsh, hglob, getFunction_optimizeDirectCalls hcan]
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
                          rw [tryBodyForwardOk_optimizeDirectCallFn]
                · rfl
  · rfl

theorem no_directCall_in_bp {bp : BProgram} (hcan : canOptimizeDirectCalls bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreDirectCall i = true := by
  unfold canOptimizeDirectCalls at hcan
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

theorem stepInstr_preDirectCall_eq {bp : BProgram} (hcan : canOptimizeDirectCalls bp = true)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreDirectCall i = true) :
    stepInstr (optimizeDirectCalls bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (optimizeDirectCalls bp).shell = bp.shell := optimizeDirectCalls_shell bp
  have hglob : (optimizeDirectCalls bp).globals = bp.globals := optimizeDirectCalls_globals bp
  have hpool : (optimizeDirectCalls bp).dictPool = bp.dictPool := optimizeDirectCalls_dictPool bp
  have hfn_some : ∀ c, ((optimizeDirectCalls bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeDirectCalls hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeDirectCalls hcan, hsh]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeDirectCalls hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeDirectCalls hcan]
  | callDirect _ _ _ _ _ => nomatch hpre
  | tailCallDirect _ _ _ _ _ => nomatch hpre
  | returnMulti _ => nomatch hpre
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem actionSafe_to_macroCase_dc {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsDirectCallMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsDirectCallMidPc bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
