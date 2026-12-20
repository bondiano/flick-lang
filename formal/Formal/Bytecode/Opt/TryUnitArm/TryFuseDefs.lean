import Formal.Bytecode.Opt.TryUnitArm.UnitMemoStep

/-!
# Fused Calls Under `try` Definitions & Structural Lemmas (`#981`, Commit 6 Part A)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data when `bf` stages a literal argument, builds `bodyCode` and
`selCode` closures, and enters `IntrinsicKind.try_` into `dst`, where `bodyCode`
unpacks its captured argument and tail-calls `calleeCode`. -/
structure TryFuseCand where
  t0 : Nat
  v0 : LitVal
  argSlot : Nat
  bSlot : Nat
  bodyCode : CodeId
  sSlot : Nat
  selCode : CodeId
  dst : Nat
  calleeCode : CodeId
  rest : List BInstr

def extractTryBodyCallee (bf : BFunction) : Option CodeId :=
  if bf.params == 2 then
    match bf.code with
    | [.drop 1, .projectOwned 2 0 0, .tailCall 3 calleeCode [2], .ret 3] => some calleeCode
    | _ => none
  else none

/-- Recognizes a guarded `tryCall` fusion candidate in `bf` when no jump enters
interior PCs `1..5`. -/
def tryCallCandidate (bp : BProgram) (bf : BFunction) : Option TryFuseCand :=
  match bf.code with
  | .literal t0 v0 :: .dup t0_r argSlot :: .drop t0_d
      :: .closure bSlot bodyCode [arg_u]
      :: .closure sSlot selCode []
      :: .intrinsic dst .try_ [b_u, s_u] :: rest =>
      if t0 == t0_r && t0 == t0_d && argSlot == arg_u
          && bSlot == b_u && sSlot == s_u
          && argSlot != t0 && bSlot != sSlot
          && (bp.getFunction selCode).isSome
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 then
        match bp.getFunction bodyCode >>= extractTryBodyCallee with
        | some calleeCode =>
            match bp.getFunction calleeCode with
            | some calleeFn =>
                if calleeFn.params == 1 then
                  some ⟨t0, v0, argSlot, bSlot, bodyCode, sSlot, selCode, dst, calleeCode, rest⟩
                else none
            | none => none
        | none => none
      else none
  | _ => none

/-- Rewrites `bf` when `tryCallCandidate bp bf` matches, replacing `.dup + .drop`
with `.move` + `.tryCall ... 6` and keeping `.closure + .closure + .try_` at
`pc = 3..5` as the guard fallback, preserving indices at `pc ≥ 6`. -/
def fuseTryCallsFn (bp : BProgram) (bf : BFunction) : BFunction :=
  match tryCallCandidate bp bf with
  | some c =>
      { bf with code :=
          .literal c.t0 c.v0
          :: .move c.argSlot c.t0
          :: .tryCall c.dst c.bodyCode c.calleeCode false [] [c.argSlot] c.selCode [] 6
          :: .closure c.bSlot c.bodyCode [c.argSlot]
          :: .closure c.sSlot c.selCode []
          :: .intrinsic c.dst .try_ [c.bSlot, c.sSlot]
          :: c.rest }
  | none => bf

def isPreTryFuse : BInstr → Bool
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

def canFuseTryCalls (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreTryFuse)

/-- Fuses eligible `Closure(body) + Closure(sel) + Try` sequences into guarded
`BInstr.tryCall` instructions across `bp`. -/
def fuseTryCalls (bp : BProgram) : BProgram :=
  if canFuseTryCalls bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, fuseTryCallsFn bp bf) }
  else bp

theorem fuseTryCalls_shell (bp : BProgram) :
    (fuseTryCalls bp).shell = bp.shell := by
  unfold fuseTryCalls
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold fuseTryCallsFn
    cases tryCallCandidate bp bf <;> rfl
  · rfl

theorem fuseTryCalls_globals (bp : BProgram) :
    (fuseTryCalls bp).globals = bp.globals := by
  unfold fuseTryCalls; split <;> rfl

theorem fuseTryCalls_dictPool (bp : BProgram) :
    (fuseTryCalls bp).dictPool = bp.dictPool := by
  unfold fuseTryCalls; split <;> rfl

theorem getFunction_fuseTryCalls {bp : BProgram}
    (hcan : canFuseTryCalls bp = true) (code : CodeId) :
    (fuseTryCalls bp).getFunction code =
      (bp.getFunction code).map (fuseTryCallsFn bp) := by
  simp only [fuseTryCalls, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

/-- Interior PCs `1..5` of a `tryCall`-fused function in `bp`. -/
def IsTryFuseMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 5) ∧ ∃ bf cand, bp.getFunction code = some bf ∧ tryCallCandidate bp bf = some cand

theorem not_tryFuseMid_zero (bp : BProgram) (c : CodeId) : ¬ IsTryFuseMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

theorem extractTryBodyCallee_spec {bf : BFunction} {callee : CodeId}
    (h : extractTryBodyCallee bf = some callee) :
    bf.params = 2 ∧ bf.code = [.drop 1, .projectOwned 2 0 0, .tailCall 3 callee [2], .ret 3] := by
  unfold extractTryBodyCallee at h
  split at h
  · rename_i hp
    split at h
    · rename_i callee' heq
      injection h with hce; subst hce
      exact ⟨eq_of_beq hp, heq⟩
    · contradiction
  · contradiction

theorem tryCallCandidate_spec {bp : BProgram} {bf : BFunction} {c : TryFuseCand}
    (h : tryCallCandidate bp bf = some c) :
    bf.code =
      .literal c.t0 c.v0 :: .dup c.t0 c.argSlot :: .drop c.t0
        :: .closure c.bSlot c.bodyCode [c.argSlot]
        :: .closure c.sSlot c.selCode []
        :: .intrinsic c.dst .try_ [c.bSlot, c.sSlot] :: c.rest ∧
    c.argSlot ≠ c.t0 ∧ c.bSlot ≠ c.sSlot ∧
    (bp.getFunction c.selCode).isSome = true ∧
    (∃ bodyFn, bp.getFunction c.bodyCode = some bodyFn ∧
      bodyFn.params = 2 ∧
      bodyFn.code = [.drop 1, .projectOwned 2 0 0, .tailCall 3 c.calleeCode [2], .ret 3]) ∧
    (∃ calleeFn, bp.getFunction c.calleeCode = some calleeFn ∧ calleeFn.params = 1) ∧
    codeAvoidsPc bf.code 1 = true ∧ codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧ codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true := by
  unfold tryCallCandidate at h
  split at h
  · rename_i _ t0 v0 t0_r argSlot t0_d bSlot bodyCode arg_u sSlot selCode dst b_u s_u rest hcode
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heq1, heq2⟩, heq3⟩, heq4⟩, heq5⟩, hne1⟩, hne2⟩, hsel⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩
      cases hb : bp.getFunction bodyCode with
      | none => rw [hb] at h; simp at h
      | some bodyFn =>
          rw [hb] at h; dsimp only [Bind.bind, Option.bind] at h
          cases hex : extractTryBodyCallee bodyFn with
          | none => rw [hex] at h; nomatch h
          | some calleeCode =>
              rw [hex] at h; dsimp only at h
              cases hc : bp.getFunction calleeCode with
              | none => rw [hc] at h; nomatch h
              | some calleeFn =>
                  rw [hc] at h; dsimp only at h
                  split at h
                  · rename_i hp1
                    injection h with hcEq; subst hcEq
                    obtain ⟨hbp, hbc⟩ := extractTryBodyCallee_spec hex
                    have e1 := eq_of_beq heq1; have e2 := eq_of_beq heq2
                    have e3 := eq_of_beq heq3; have e4 := eq_of_beq heq4
                    have e5 := eq_of_beq heq5
                    subst e1; subst e2; subst e3; subst e4; subst e5
                    exact ⟨hcode, hne1, hne2, hsel, ⟨bodyFn, hb, hbp, hbc⟩,
                      ⟨calleeFn, hc, eq_of_beq hp1⟩, ha1, ha2, ha3, ha4, ha5⟩
                  · contradiction
    · contradiction
  · contradiction

theorem fuseTryCallsFn_of_pc_ge_6 (bp : BProgram) (bf : BFunction) {pc : Nat} (hpc : 6 ≤ pc) :
    (fuseTryCallsFn bp bf).code[pc]? = bf.code[pc]? := by
  unfold fuseTryCallsFn
  cases hcand : tryCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := tryCallCandidate_spec hcand
      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 6 := ⟨pc - 6, by omega⟩
      rw [hcode]; rfl

theorem scalarArmNum_fuseTryCallsFn (bp : BProgram) (bf : BFunction) :
    scalarArmNum (fuseTryCallsFn bp bf) = scalarArmNum bf := by
  unfold fuseTryCallsFn
  cases hcand : tryCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := tryCallCandidate_spec hcand
      unfold scalarArmNum
      dsimp only
      rw [hcode]

theorem scalarPerformFast_fuseTryCalls {bp : BProgram}
    (hcan : canFuseTryCalls bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (fuseTryCalls bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_fuseTryCalls hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_fuseTryCallsFn]

theorem no_tryCall_in_bp {bp : BProgram} (hcan : canFuseTryCalls bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreTryFuse i = true := by
  unfold canFuseTryCalls at hcan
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

theorem stepInstr_preTryFuse_eq {bp : BProgram} (hcan : canFuseTryCalls bp = true)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreTryFuse i = true) :
    stepInstr (fuseTryCalls bp) s f rest i = stepInstr bp s f rest i := by
  have hsh : (fuseTryCalls bp).shell = bp.shell := fuseTryCalls_shell bp
  have hglob : (fuseTryCalls bp).globals = bp.globals := fuseTryCalls_globals bp
  have hpool : (fuseTryCalls bp).dictPool = bp.dictPool := fuseTryCalls_dictPool bp
  have hfn_some : ∀ c, ((fuseTryCalls bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_fuseTryCalls hcan]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_fuseTryCalls hcan, hsh]
  | tryCall _ _ _ _ _ _ _ _ _ => nomatch hpre
  | performUnitMemo _ _ _ _ => nomatch hpre
  | callDirect _ _ _ _ _ => nomatch hpre
  | tailCallDirect _ _ _ _ _ => nomatch hpre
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

theorem actionSafe_to_macroCase_tf {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsTryFuseMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsTryFuseMidPc bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
