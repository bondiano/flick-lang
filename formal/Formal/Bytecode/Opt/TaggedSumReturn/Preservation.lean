import Formal.Bytecode.Opt.TaggedSumReturn.Defs

/-!
# Preservation Lemmas for 2-Tag Sum Multi-Register Returns (`#2117`)

Proves `BadTaggedSum` safety and instruction-step preservation for all
unchanged PCs and pre-existing direct functions under `optimizeTaggedSumReturn`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- True if `(code, pc)` is an interior PC `1..3` of a rewritten 2-tag sum site. -/
def IsTaggedSumMidPc (bp : BProgram) (vT : LitVal) (vF : Option LitVal)
    (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ taggedSumMatch bp vT vF bf = some cand

/-- Combined safety invariant for `optimizeTaggedSumReturn`: no frame sits at an
interior PC `1..3` of a rewritten site OR at an undefined code ID outside `bp`. -/
def BadTaggedSum (bp : BProgram) (vT : LitVal) (vF : Option LitVal)
    (code : CodeId) (pc : Nat) : Prop :=
  IsTaggedSumMidPc bp vT vF code pc ∨
  ((bp.getFunction code).isNone = true ∧ (bp.getDirectFunction code).isNone = true)

theorem not_badTaggedSum_zero_fn {bp : BProgram} {vT : LitVal} {vF : Option LitVal}
    (c : CodeId) (hs : (bp.getFunction c).isSome = true) :
    ¬ BadTaggedSum bp vT vF c 0 := by
  rintro (⟨h13, _⟩ | ⟨hnone, _⟩)
  · omega
  · cases h : bp.getFunction c <;> simp [h] at hs hnone

theorem not_badTaggedSum_zero_dir {bp : BProgram} {vT : LitVal} {vF : Option LitVal}
    (c : CodeId) (hs : (bp.getDirectFunction c).isSome = true) :
    ¬ BadTaggedSum bp vT vF c 0 := by
  rintro (⟨h13, _⟩ | ⟨_, hnone⟩)
  · omega
  · cases h : bp.getDirectFunction c <;> simp [h] at hs hnone

theorem optimizeTaggedSumFn_of_pc_ge_4 (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction)
    {pc : Nat} (hpc : 4 ≤ pc) :
    (optimizeTaggedSumFn bp sretCode vT vF bf).code[pc]? = bf.code[pc]? := by
  unfold optimizeTaggedSumFn
  cases hm : taggedSumMatch bp vT vF bf with
  | none => rfl
  | some c =>
      dsimp only
      obtain ⟨hc, _, _⟩ := taggedSumMatch_spec hm
      obtain ⟨_, _, _, _, hspec⟩ := taggedSumCandidate_spec hc
      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 4 := ⟨pc - 4, by omega⟩
      cases hdst : c.dst with
      | some d =>
          rw [hdst] at hspec; dsimp only at hspec ⊢
          rw [hspec.1]; rfl
      | none =>
          rw [hdst] at hspec; dsimp only at hspec ⊢
          rw [hspec.1]; rfl

theorem scalarArmNum_optimizeTaggedSumFn (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction) :
    scalarArmNum (optimizeTaggedSumFn bp sretCode vT vF bf) = scalarArmNum bf := by
  unfold optimizeTaggedSumFn
  cases hm : taggedSumMatch bp vT vF bf with
  | none => rfl
  | some c =>
      dsimp only
      obtain ⟨hc, _, _⟩ := taggedSumMatch_spec hm
      obtain ⟨_, _, _, _, hspec⟩ := taggedSumCandidate_spec hc
      cases hdst : c.dst with
      | some d =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold scalarArmNum; rw [hspec.1]
      | none =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold scalarArmNum; rw [hspec.1]

theorem unitMemoArm_optimizeTaggedSumFn (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction) :
    unitMemoArm (optimizeTaggedSumFn bp sretCode vT vF bf) = unitMemoArm bf := by
  unfold optimizeTaggedSumFn
  cases hm : taggedSumMatch bp vT vF bf with
  | none => rfl
  | some c =>
      dsimp only
      obtain ⟨hc, _, _⟩ := taggedSumMatch_spec hm
      obtain ⟨_, _, _, _, hspec⟩ := taggedSumCandidate_spec hc
      cases hdst : c.dst with
      | some d =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold unitMemoArm; simp [hspec.1]
      | none =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold unitMemoArm; simp [hspec.1]

theorem tryBodyForwardOk_optimizeTaggedSumFn (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction) (callee : CodeId) :
    tryBodyForwardOk (optimizeTaggedSumFn bp sretCode vT vF bf) callee =
      tryBodyForwardOk bf callee := by
  unfold optimizeTaggedSumFn
  cases hm : taggedSumMatch bp vT vF bf with
  | none => rfl
  | some c =>
      dsimp only
      obtain ⟨hc, _, _⟩ := taggedSumMatch_spec hm
      obtain ⟨_, _, _, _, hspec⟩ := taggedSumCandidate_spec hc
      cases hdst : c.dst with
      | some d =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold tryBodyForwardOk; simp [hspec.1]
      | none =>
          rw [hdst] at hspec; dsimp only at hspec ⊢; unfold tryBodyForwardOk; simp [hspec.1]

theorem scalarPerformFast_optimizeTaggedSumReturn {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    (sBase : State) (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeTaggedSumReturn bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeTaggedSumReturn hcan hpay]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeTaggedSumFn]

theorem unitMemoPerformFast_optimizeTaggedSumReturn {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    (sBase : State) (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeTaggedSumReturn bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeTaggedSumReturn hcan hpay]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeTaggedSumFn]

theorem tryCallFast_optimizeTaggedSumReturn {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    (sBase : State) (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeTaggedSumReturn bp) sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc := by
  have hsh := optimizeTaggedSumReturn_shell bp
  have hglob := optimizeTaggedSumReturn_globals bp
  unfold tryCallFast
  simp only [hsh, hglob, getFunction_optimizeTaggedSumReturn hcan hpay]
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
                          rw [tryBodyForwardOk_optimizeTaggedSumFn]
                · rfl
  · rfl

theorem directCallFast_optimizeTaggedSumReturn {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    (sBase : State) (f : Frame) (rest : List Frame)
    (dsts : List Nat) (code : Nat) (args : List Nat)
    (guardGlobals : List (Nat × Nat)) (hitPc : Nat) (isTail : Bool)
    (hne : code ≠ freshSumCodeId bp) :
    directCallFast (optimizeTaggedSumReturn bp) sBase f rest
        dsts code args guardGlobals hitPc isTail =
      directCallFast bp sBase f rest
        dsts code args guardGlobals hitPc isTail := by
  have hglob := optimizeTaggedSumReturn_globals bp
  have hfn := getFunction_optimizeTaggedSumReturn hcan hpay code
  have hdir := getDirectFunction_optimizeTaggedSumReturn_ne hcan hpay hne
  have hisSome : (((optimizeTaggedSumReturn bp).getFunction code).orElse
        (fun _ => (optimizeTaggedSumReturn bp).getDirectFunction code)).isSome =
      ((bp.getFunction code).orElse (fun _ => bp.getDirectFunction code)).isSome := by
    rw [hfn, hdir]
    cases bp.getFunction code <;> cases bp.getDirectFunction code <;> rfl
  have hpush : ∀ (st : State) (vs : List Val) (d : Dest),
      pushDirectFrame (optimizeTaggedSumReturn bp) st code vs d =
        pushDirectFrame bp st code vs d := by
    intro st vs d
    unfold pushDirectFrame
    rw [hfn, hdir]
    cases bp.getFunction code with
    | some fn =>
        simp only [Option.map_some, Option.orElse_some, directEnterFrame,
                   optimizeTaggedSumFn_params]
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
            | cons d0 ds0 => cases ds0 <;> exact hpush _ _ _

theorem stepInstr_preTaggedSum_eq {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreTaggedSum (freshSumCodeId bp) i = true) :
    stepInstr (optimizeTaggedSumReturn bp) s f rest i = stepInstr bp s f rest i := by
  have hsh := optimizeTaggedSumReturn_shell bp
  have hpool := optimizeTaggedSumReturn_dictPool bp
  have hglob := optimizeTaggedSumReturn_globals bp
  have hfn_some : ∀ c, ((optimizeTaggedSumReturn bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeTaggedSumReturn hcan hpay]; cases bp.getFunction c <;> rfl
  cases i with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeTaggedSumReturn hcan hpay, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeTaggedSumReturn hcan hpay]
  | performUnitMemo dst effect op unit =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [unitMemoPerformFast_optimizeTaggedSumReturn hcan hpay, hsh]
  | callDirect dsts c args guardGlobals hitPc =>
      have hne : c ≠ freshSumCodeId bp := by simpa [isPreTaggedSum] using hpre
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeTaggedSumReturn hcan hpay _ _ _ _ _ _ _ _ false hne]
  | tailCallDirect dsts c args guardGlobals hitPc =>
      have hne : c ≠ freshSumCodeId bp := by simpa [isPreTaggedSum] using hpre
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [directCallFast_optimizeTaggedSumReturn hcan hpay _ _ _ _ _ _ _ _ true hne]
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem no_taggedSum_in_bp_fn {bp : BProgram} (hcan : canTaggedSumReturn bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreTaggedSum (freshSumCodeId bp) i = true := by
  unfold canTaggedSumReturn at hcan
  simp only [Bool.and_eq_true] at hcan
  unfold BProgram.instrAt BProgram.getFunction at hins
  cases hfnd : bp.functions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.functions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hcan.1.2) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

theorem no_taggedSum_in_bp_dir {bp : BProgram} (hcan : canTaggedSumReturn bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.directInstrAt code pc = some i) :
    isPreTaggedSum (freshSumCodeId bp) i = true := by
  unfold canTaggedSumReturn at hcan
  simp only [Bool.and_eq_true] at hcan
  unfold BProgram.directInstrAt BProgram.getDirectFunction at hins
  cases hfnd : bp.directFunctions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.directFunctions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hcan.2) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

theorem directInstrAt_none_of_getFunction_ts {bp : BProgram}
    (hcan : canTaggedSumReturn bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canTaggedSumReturn at hcan
  simp only [Bool.and_eq_true] at hcan
  unfold BProgram.directInstrAt BProgram.getDirectFunction
  cases hf : bp.directFunctions.find? (fun p => p.1 == code) with
  | none => rfl
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = code := by simpa using List.find?_some hf
      have hnone := (List.all_eq_true.mp hcan.1.1.2) p hmem
      rw [heq, hfn] at hnone; simp at hnone

end Flick.Bytecode
