import Formal.Bytecode.Opt.SeqNext

/-!
# 2-Tag Sum Multi-Register Return Definitions (`#2117`)

Extends `BInstr.returnMulti` + multi-destination `BInstr.callDirect` to direct
callees that dynamically choose between two tagged constructors (`tagT` with
payload `vT` vs `tagF` with payload `vF` for `Result`, or nullary `tagF` with
no payload for `Option`).

Synthesizes a fresh 2-register direct entry point `sretCode` in
`bp.directFunctions` returning `[.bool true, vT]` on the true arm and
`[.bool false, vF]` (or `[.bool false, .unit]` on the 0-arity arm), and
rewrites callers matching `taggedSumCandidate` to `callDirect` + `branch`
without ever projecting an inactive payload on the 0-arity arm.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for 2-tag sum multi-register return rewriting (`#2117`). -/
structure TaggedSumCand where
  arg : Nat
  sel : Bool
  ret : Nat
  calleeCode : CodeId
  tagT : Nat
  vT : LitVal
  tagF : Nat
  vF : Option LitVal
  dst : Option Nat
  rest : List BInstr

/-- Computes a `CodeId` strictly greater than every function ID in both
`bp.functions` and `bp.directFunctions`. -/
def freshSumCodeId (bp : BProgram) : CodeId :=
  max ((bp.functions.map Prod.fst).foldl max 0)
      ((bp.directFunctions.map Prod.fst).foldl max 0) + 1

/-- Recognizes a 1-parameter 2-tag sum callee choosing between `tagT(vT)` and
either `tagF(vF)` (`Result`) or nullary `tagF()` (`Option`). -/
def extractTaggedSumCallee (bf : BFunction) :
    Option (Nat × LitVal × Nat × Option LitVal) :=
  if bf.params == 1 then
    match bf.code with
    | [.branch 0 1 4,
       .literal 1 vT, .construct 2 tagT [1] [] .aggregate none, .ret 2,
       .literal 1 vF, .construct 2 tagF [1] [] .aggregate none, .ret 2] =>
        some (tagT, vT, tagF, some vF)
    | [.branch 0 1 4,
       .literal 1 vT, .construct 2 tagT [1] [] .aggregate none, .ret 2,
       .construct 2 tagF [] [] .aggregate none, .ret 2] =>
        some (tagT, vT, tagF, none)
    | _ => none
  else none

/-- The synthesized 1-arg, 2-return direct entry point returning
`[Bool(isTrue), payload_or_Unit]` via `BInstr.returnMulti`. -/
def taggedSumRetFn (vT : LitVal) (vF : Option LitVal) : BFunction :=
  { params := 1, slots := 3, code :=
      [.branch 0 1 4,
       .literal 1 (.bool true), .literal 2 vT, .returnMulti [1, 2],
       .literal 1 (.bool false), .literal 2 (vF.getD .unit), .returnMulti [1, 2]] }

/-- Recognizes a 2-tag sum call + immediate consumer at `pc = 0..3` of `bf`
when `rest` (`pc ≥ 4`) never jumps into interior PCs `1..3`. -/
def taggedSumCandidate (bp : BProgram) (bf : BFunction) : Option TaggedSumCand :=
  match bf.code with
  | .literal arg (.bool b)
      :: .call ret calleeCode [arg_u]
      :: .projectOwned dst ret_u 0
      :: .jump 4
      :: rest =>
      if arg == arg_u && ret == ret_u && ret != dst
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        match bp.getFunction calleeCode >>= extractTaggedSumCallee with
        | some (tagT, vT, tagF, vF) =>
            if b || vF.isSome then
              some ⟨arg, b, ret, calleeCode, tagT, vT, tagF, vF, some dst, rest⟩
            else none
        | none => none
      else none
  | .literal arg (.bool false)
      :: .call ret calleeCode [arg_u]
      :: .drop ret_u
      :: .jump 4
      :: rest =>
      if arg == arg_u && ret == ret_u && ret != arg
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        match bp.getFunction calleeCode >>= extractTaggedSumCallee with
        | some (tagT, vT, tagF, none) =>
            some ⟨arg, false, ret, calleeCode, tagT, vT, tagF, none, none, rest⟩
        | _ => none
      else none
  | _ => none

/-- Selects the `(vT, vF)` payload pair for the first eligible candidate in `bp`. -/
def firstTaggedSumPayloads (bp : BProgram) : Option (LitVal × Option LitVal) :=
  bp.functions.findSome? fun (_, bf) =>
    (taggedSumCandidate bp bf).map fun c => (c.vT, c.vF)

/-- Matches `taggedSumCandidate bp bf` only when its callee payloads agree with
the synthesized `sretCode`'s `(vT, vF)`. -/
def taggedSumMatch (bp : BProgram) (vT : LitVal) (vF : Option LitVal) (bf : BFunction) :
    Option TaggedSumCand :=
  match taggedSumCandidate bp bf with
  | some c => if decide (c.vT = vT ∧ c.vF = vF) then some c else none
  | none => none

/-- Rewrites `bf` when `taggedSumMatch bp vT vF bf` matches, keeping all PCs
at `pc ≥ 4` aligned. -/
def optimizeTaggedSumFn (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction) : BFunction :=
  match taggedSumMatch bp vT vF bf with
  | some c =>
      match c.dst with
      | some d =>
          { bf with code :=
              .literal c.arg (.bool c.sel)
              :: .callDirect [c.ret, d] sretCode [c.arg] [] 2
              :: .branch c.ret 4 3
              :: .jump 4
              :: c.rest }
      | none =>
          { bf with code :=
              .literal c.arg (.bool false)
              :: .callDirect [c.ret, c.arg] sretCode [c.arg] [] 2
              :: .branch c.ret 4 3
              :: .drop c.arg
              :: c.rest }
  | none => bf

def isPreTaggedSum (sretCode : CodeId) : BInstr → Bool
  | .callDirect _ c _ _ _ | .tailCallDirect _ c _ _ _ => c != sretCode
  | _ => true

def canTaggedSumReturn (bp : BProgram) : Bool :=
  let sretCode := freshSumCodeId bp
  nodupB (bp.functions.map Prod.fst) &&
  nodupB (bp.directFunctions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone) &&
  bp.functions.all (fun p => p.2.code.all (isPreTaggedSum sretCode)) &&
  bp.directFunctions.all (fun p => p.2.code.all (isPreTaggedSum sretCode))

/-- Rewrites eligible 2-tag sum calls across `bp` to 2-register `returnMulti`
entry points in `directFunctions` (`#2117`). -/
def optimizeTaggedSumReturn (bp : BProgram) : BProgram :=
  if canTaggedSumReturn bp then
    match firstTaggedSumPayloads bp with
    | some (vT, vF) =>
        let sretCode := freshSumCodeId bp
        { bp with
          functions := bp.functions.map fun (c, bf) =>
            (c, optimizeTaggedSumFn bp sretCode vT vF bf)
          directFunctions := (sretCode, taggedSumRetFn vT vF) :: bp.directFunctions }
    | none => bp
  else bp

theorem freshSumCodeId_not_mem_fn (bp : BProgram) (p : CodeId × BFunction)
    (hp : p ∈ bp.functions) : p.1 ≠ freshSumCodeId bp := by
  have hmem : p.1 ∈ bp.functions.map Prod.fst := List.mem_map_of_mem hp
  have hle : p.1 ≤ (bp.functions.map Prod.fst).foldl max 0 := foldl_max_ge_mem hmem 0
  exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans hle (Nat.le_max_left _ _)))

theorem freshSumCodeId_not_mem_dir (bp : BProgram) (p : CodeId × BFunction)
    (hp : p ∈ bp.directFunctions) : p.1 ≠ freshSumCodeId bp := by
  have hmem : p.1 ∈ bp.directFunctions.map Prod.fst := List.mem_map_of_mem hp
  have hle : p.1 ≤ (bp.directFunctions.map Prod.fst).foldl max 0 := foldl_max_ge_mem hmem 0
  exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans hle (Nat.le_max_right _ _)))

theorem getFunction_freshSumCodeId_none (bp : BProgram) :
    bp.getFunction (freshSumCodeId bp) = none := by
  unfold BProgram.getFunction
  cases hf : bp.functions.find? (fun p => p.1 == freshSumCodeId bp) with
  | none => rfl
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = freshSumCodeId bp := by simpa using List.find?_some hf
      exact False.elim (freshSumCodeId_not_mem_fn bp p hmem heq)

theorem getDirectFunction_freshSumCodeId_none (bp : BProgram) :
    bp.getDirectFunction (freshSumCodeId bp) = none := by
  unfold BProgram.getDirectFunction
  cases hf : bp.directFunctions.find? (fun p => p.1 == freshSumCodeId bp) with
  | none => rfl
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = freshSumCodeId bp := by simpa using List.find?_some hf
      exact False.elim (freshSumCodeId_not_mem_dir bp p hmem heq)

theorem optimizeTaggedSumFn_params (bp : BProgram) (sretCode : CodeId)
    (vT : LitVal) (vF : Option LitVal) (bf : BFunction) :
    (optimizeTaggedSumFn bp sretCode vT vF bf).params = bf.params := by
  unfold optimizeTaggedSumFn
  cases taggedSumMatch bp vT vF bf with
  | none => rfl
  | some c => dsimp only; cases c.dst <;> rfl

theorem optimizeTaggedSumReturn_shell (bp : BProgram) :
    (optimizeTaggedSumReturn bp).shell = bp.shell := by
  unfold optimizeTaggedSumReturn
  split
  · cases firstTaggedSumPayloads bp with
    | none => rfl
    | some p =>
        rcases p with ⟨vT, vF⟩
        simp only [BProgram.shell, List.map_map]
        congr 1; apply List.map_congr_left
        rintro ⟨c, bf⟩ _; dsimp [Function.comp]
        simp [optimizeTaggedSumFn_params]
  · rfl

theorem optimizeTaggedSumReturn_globals (bp : BProgram) :
    (optimizeTaggedSumReturn bp).globals = bp.globals := by
  unfold optimizeTaggedSumReturn
  split
  · cases firstTaggedSumPayloads bp <;> rfl
  · rfl

theorem optimizeTaggedSumReturn_dictPool (bp : BProgram) :
    (optimizeTaggedSumReturn bp).dictPool = bp.dictPool := by
  unfold optimizeTaggedSumReturn
  split
  · cases firstTaggedSumPayloads bp <;> rfl
  · rfl

theorem getFunction_optimizeTaggedSumReturn {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF)) (code : CodeId) :
    (optimizeTaggedSumReturn bp).getFunction code =
      (bp.getFunction code).map (optimizeTaggedSumFn bp (freshSumCodeId bp) vT vF) := by
  simp only [optimizeTaggedSumReturn, hcan, hpay, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeTaggedSumReturn_eq {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF)) :
    (optimizeTaggedSumReturn bp).getDirectFunction (freshSumCodeId bp) =
      some (taggedSumRetFn vT vF) := by
  simp [optimizeTaggedSumReturn, hcan, hpay, BProgram.getDirectFunction]

theorem getDirectFunction_optimizeTaggedSumReturn_ne {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    {c : CodeId} (hne : c ≠ freshSumCodeId bp) :
    (optimizeTaggedSumReturn bp).getDirectFunction c = bp.getDirectFunction c := by
  have hbeq : (freshSumCodeId bp == c) = false := beq_false_of_ne hne.symm
  simp [optimizeTaggedSumReturn, hcan, hpay, BProgram.getDirectFunction, hbeq]

theorem taggedSumCandidate_spec {bp : BProgram} {bf : BFunction} {cand : TaggedSumCand}
    (hc : taggedSumCandidate bp bf = some cand) :
    (∃ calleeFn, bp.getFunction cand.calleeCode = some calleeFn ∧
      extractTaggedSumCallee calleeFn = some (cand.tagT, cand.vT, cand.tagF, cand.vF)) ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true ∧
    (match cand.dst with
     | some d =>
         bf.code = .literal cand.arg (.bool cand.sel)
           :: .call cand.ret cand.calleeCode [cand.arg]
           :: .projectOwned d cand.ret 0
           :: .jump 4
           :: cand.rest ∧
         cand.ret ≠ d ∧ (cand.sel = true ∨ cand.vF.isSome = true)
     | none =>
         bf.code = .literal cand.arg (.bool false)
           :: .call cand.ret cand.calleeCode [cand.arg]
           :: .drop cand.ret
           :: .jump 4
           :: cand.rest ∧
         cand.sel = false ∧ cand.vF = none ∧ cand.ret ≠ cand.arg) := by
  unfold taggedSumCandidate at hc
  split at hc
  · rename_i _ arg b ret calleeCode arg_u dst ret_u rest hcode
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, ha1⟩, ha2⟩, ha3⟩ := hcond
      cases hlu : bp.getFunction calleeCode with
      | none => rw [hlu] at hc; simp only [Bind.bind, Option.bind] at hc; nomatch hc
      | some cfn =>
          rw [hlu] at hc; simp only [Bind.bind, Option.bind] at hc
          cases hex : extractTaggedSumCallee cfn with
          | none => rw [hex] at hc; nomatch hc
          | some tup =>
              rcases tup with ⟨tagT, vT, tagF, vF⟩
              rw [hex] at hc; dsimp only at hc
              split at hc
              · rename_i hbv
                injection hc with hc; subst hc
                refine ⟨⟨cfn, hlu, hex⟩, ha1, ha2, ha3, hcode, hne, ?_⟩
                simpa [Bool.or_eq_true] using hbv
              · nomatch hc
    · nomatch hc
  · rename_i _ arg ret calleeCode arg_u ret_u rest hcode
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, ha1⟩, ha2⟩, ha3⟩ := hcond
      cases hlu : bp.getFunction calleeCode with
      | none => rw [hlu] at hc; simp only [Bind.bind, Option.bind] at hc; nomatch hc
      | some cfn =>
          rw [hlu] at hc; simp only [Bind.bind, Option.bind] at hc
          cases hex : extractTaggedSumCallee cfn with
          | none => rw [hex] at hc; nomatch hc
          | some tup =>
              rcases tup with ⟨tagT, vT, tagF, vF⟩
              rw [hex] at hc
              cases vF with
              | some _ => nomatch hc
              | none =>
                  injection hc with hc; subst hc
                  exact ⟨⟨cfn, hlu, hex⟩, ha1, ha2, ha3, hcode, rfl, rfl, hne⟩
    · nomatch hc
  · nomatch hc

theorem taggedSumMatch_spec {bp : BProgram} {vT : LitVal} {vF : Option LitVal}
    {bf : BFunction} {cand : TaggedSumCand}
    (hm : taggedSumMatch bp vT vF bf = some cand) :
    taggedSumCandidate bp bf = some cand ∧ cand.vT = vT ∧ cand.vF = vF := by
  unfold taggedSumMatch at hm
  cases hc : taggedSumCandidate bp bf with
  | none => rw [hc] at hm; nomatch hm
  | some c =>
      rw [hc] at hm; dsimp only at hm
      split at hm
      · rename_i hdec
        injection hm with hm; subst hm
        have ⟨h1, h2⟩ := of_decide_eq_true hdec
        exact ⟨rfl, h1, h2⟩
      · nomatch hm

end Flick.Bytecode
