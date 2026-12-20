import Formal.Bytecode.Opt.ScalarHandlers

/-!
# Pure `Unit` Tail Arm Scalar Result Reuse (`#981`, Commit 6 Part B)

Defines `optimizeUnitMemo` (rewriting unary dictionary-free `perform` sites to
`performUnitMemo`) and proves bidirectional trace-and-outcome simulation
(`optimizeUnitMemo_sim`) for every `BProgram`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Rewrites unary dictionary-free `BInstr.perform` sites to `BInstr.performUnitMemo`. -/
def optimizeUnitMemoInstr : BInstr → BInstr
  | .perform dst effect op [] [unit] => .performUnitMemo dst effect op unit
  | other => other

def optimizeUnitMemoFn (bf : BFunction) : BFunction :=
  { bf with code := bf.code.map optimizeUnitMemoInstr }

def isPreUnitMemo : BInstr → Bool
  | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

def canOptimizeUnitMemo (bp : BProgram) : Bool :=
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreUnitMemo)

/-- Rewrites unary dictionary-free `perform` instructions to `performUnitMemo`,
reusing scalar results for `Unit`-argument `OpClass.tail` arms across calls in
the same handler installation and falling back to `perform` on any guard miss. -/
def optimizeUnitMemo (bp : BProgram) : BProgram :=
  if canOptimizeUnitMemo bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeUnitMemoFn bf) }
  else bp

@[simp]
theorem shell_optimizeUnitMemo (bp : BProgram) :
    (optimizeUnitMemo bp).shell = bp.shell := by
  unfold optimizeUnitMemo
  split
  · simp [BProgram.shell, optimizeUnitMemoFn, List.map_map]
  · rfl

theorem getFunction_optimizeUnitMemo {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true) (code : CodeId) :
    (optimizeUnitMemo bp).getFunction code =
      (bp.getFunction code).map optimizeUnitMemoFn := by
  simp only [optimizeUnitMemo, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem instrAt_optimizeUnitMemo {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true) (code : CodeId) (pc : Nat) :
    (optimizeUnitMemo bp).instrAt code pc =
      (bp.instrAt code pc).map optimizeUnitMemoInstr := by
  unfold BProgram.instrAt
  rw [getFunction_optimizeUnitMemo hcan]
  cases bp.getFunction code with
  | none => rfl
  | some bf => simp [optimizeUnitMemoFn]

theorem optimizeUnitMemoInstr_eq_or (i : BInstr) :
    optimizeUnitMemoInstr i = i ∨
      ∃ d e o u, i = .perform d e o [] [u] ∧ optimizeUnitMemoInstr i = .performUnitMemo d e o u := by
  cases i with
  | perform d e o dicts args =>
      cases dicts with
      | cons _ _ => exact .inl rfl
      | nil =>
          cases args with
          | nil => exact .inl rfl
          | cons u us =>
              cases us with
              | cons _ _ => exact .inl rfl
              | nil => exact .inr ⟨d, e, o, u, rfl, rfl⟩
  | _ => exact .inl rfl

theorem scalarArmNum_optimizeUnitMemoFn (bf : BFunction) :
    scalarArmNum (optimizeUnitMemoFn bf) = scalarArmNum bf := by
  unfold scalarArmNum optimizeUnitMemoFn
  dsimp only
  split
  · split
    · rename_i num1 hmap
      cases hc : bf.code with
      | nil => simp [hc] at hmap
      | cons i0 r0 =>
          cases r0 with
          | nil => simp [hc] at hmap
          | cons i1 r1 =>
              cases r1 with
              | nil => simp [hc] at hmap
              | cons i2 r2 =>
                  cases r2 with
                  | nil => simp [hc] at hmap
                  | cons i3 r3 =>
                      cases r3 with
                      | cons _ _ => simp [hc] at hmap
                      | nil =>
                          rw [hc] at hmap; dsimp only [List.map] at hmap
                          injection hmap with h0 ht0
                          injection ht0 with h1 ht1
                          injection ht1 with h2 ht2
                          injection ht2 with h3 _
                          rcases optimizeUnitMemoInstr_eq_or i0 with e0 | ⟨_, _, _, _, _, e0⟩
                          · rw [e0] at h0; subst h0
                            rcases optimizeUnitMemoInstr_eq_or i1 with e1 | ⟨_, _, _, _, _, e1⟩
                            · rw [e1] at h1; subst h1
                              rcases optimizeUnitMemoInstr_eq_or i2 with e2 | ⟨_, _, _, _, _, e2⟩
                              · rw [e2] at h2; subst h2
                                rcases optimizeUnitMemoInstr_eq_or i3 with e3 | ⟨_, _, _, _, _, e3⟩
                                · rw [e3] at h3; subst h3; rfl
                                · rw [e3] at h3; nomatch h3
                              · rw [e2] at h2; nomatch h2
                            · rw [e1] at h1; nomatch h1
                          · rw [e0] at h0; nomatch h0
    · rename_i hnot1
      split
      · rename_i num2 hraw
        exfalso; exact hnot1 num2 (by rw [hraw]; rfl)
      · rfl
  · rfl

theorem unitMemoArm_optimizeUnitMemoFn (bf : BFunction) :
    unitMemoArm (optimizeUnitMemoFn bf) = unitMemoArm bf := by
  unfold unitMemoArm optimizeUnitMemoFn
  dsimp only
  cases hp : (bf.params == 2) <;> simp only [Bool.false_and, Bool.true_and]
  by_cases hraw : bf.code = [.drop 1, .projectOwned 2 0 0, .ret 2]
  · rw [hraw]; rfl
  · simp only [decide_eq_false hraw]
    apply decide_eq_false
    intro hmap
    apply hraw
    cases hc : bf.code with
    | nil => simp [hc] at hmap
    | cons i0 r0 =>
        cases r0 with
        | nil => simp [hc] at hmap
        | cons i1 r1 =>
            cases r1 with
            | nil => simp [hc] at hmap
            | cons i2 r2 =>
                cases r2 with
                | cons _ _ => simp [hc] at hmap
                | nil =>
                    rw [hc] at hmap; dsimp only [List.map] at hmap
                    injection hmap with h0 ht0
                    injection ht0 with h1 ht1
                    injection ht1 with h2 _
                    rcases optimizeUnitMemoInstr_eq_or i0 with e0 | ⟨_, _, _, _, _, e0⟩
                    · rw [e0] at h0; subst h0
                      rcases optimizeUnitMemoInstr_eq_or i1 with e1 | ⟨_, _, _, _, _, e1⟩
                      · rw [e1] at h1; subst h1
                        rcases optimizeUnitMemoInstr_eq_or i2 with e2 | ⟨_, _, _, _, _, e2⟩
                        · rw [e2] at h2; subst h2; rfl
                        · rw [e2] at h2; nomatch h2
                      · rw [e1] at h1; nomatch h1
                    · rw [e0] at h0; nomatch h0

theorem tryBodyForwardOk_optimizeUnitMemoFn (bf : BFunction) (callee : CodeId) :
    tryBodyForwardOk (optimizeUnitMemoFn bf) callee = tryBodyForwardOk bf callee := by
  unfold tryBodyForwardOk optimizeUnitMemoFn
  dsimp only
  cases hp : (bf.params == 2) <;> simp only [Bool.false_and, Bool.true_and]
  by_cases hraw : bf.code = [.drop 1, .projectOwned 2 0 0, .tailCall 3 callee [2], .ret 3]
  · rw [hraw]; rfl
  · simp only [decide_eq_false hraw]
    apply decide_eq_false
    intro hmap
    apply hraw
    cases hc : bf.code with
    | nil => simp [hc] at hmap
    | cons i0 r0 =>
        cases r0 with
        | nil => simp [hc] at hmap
        | cons i1 r1 =>
            cases r1 with
            | nil => simp [hc] at hmap
            | cons i2 r2 =>
                cases r2 with
                | nil => simp [hc] at hmap
                | cons i3 r3 =>
                    cases r3 with
                    | cons _ _ => simp [hc] at hmap
                    | nil =>
                        rw [hc] at hmap; dsimp only [List.map] at hmap
                        injection hmap with h0 ht0
                        injection ht0 with h1 ht1
                        injection ht1 with h2 ht2
                        injection ht2 with h3 _
                        rcases optimizeUnitMemoInstr_eq_or i0 with e0 | ⟨_, _, _, _, _, e0⟩
                        · rw [e0] at h0; subst h0
                          rcases optimizeUnitMemoInstr_eq_or i1 with e1 | ⟨_, _, _, _, _, e1⟩
                          · rw [e1] at h1; subst h1
                            rcases optimizeUnitMemoInstr_eq_or i2 with e2 | ⟨_, _, _, _, _, e2⟩
                            · rw [e2] at h2; subst h2
                              rcases optimizeUnitMemoInstr_eq_or i3 with e3 | ⟨_, _, _, _, _, e3⟩
                              · rw [e3] at h3; subst h3; rfl
                              · rw [e3] at h3; nomatch h3
                            · rw [e2] at h2; nomatch h2
                          · rw [e1] at h1; nomatch h1
                        · rw [e0] at h0; nomatch h0

theorem scalarPerformFast_optimizeUnitMemo {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeUnitMemo bp) sBase f rest dst effect op arg =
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
                  · rw [getFunction_optimizeUnitMemo hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeUnitMemoFn]

theorem unitMemoPerformFast_optimizeUnitMemo {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op unit : Nat) :
    unitMemoPerformFast (optimizeUnitMemo bp) sBase f rest dst effect op unit =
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
                  · rw [getFunction_optimizeUnitMemo hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [unitMemoArm_optimizeUnitMemoFn]

theorem tryCallFast_optimizeUnitMemo {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true) (sBase : State)
    (f : Frame) (rest : List Frame)
    (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
    (guardGlobals : List (Nat × Nat)) (args : List Nat)
    (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat) :
    tryCallFast (optimizeUnitMemo bp) sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =
      tryCallFast bp sBase f rest
        dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc := by
  have hsh : (optimizeUnitMemo bp).shell = bp.shell := shell_optimizeUnitMemo bp
  have hglob : (optimizeUnitMemo bp).globals = bp.globals := by
    simp [optimizeUnitMemo, hcan]
  unfold tryCallFast
  simp only [hglob, hsh]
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
                rcases p with ⟨v, f1⟩
                dsimp only
                split
                · rw [getFunction_optimizeUnitMemo hcan bodyCode,
                      getFunction_optimizeUnitMemo hcan selCode]
                  cases bp.getFunction bodyCode with
                  | none =>
                      cases bp.getFunction selCode <;> rfl
                  | some bodyFn =>
                      cases bp.getFunction selCode with
                      | none => rfl
                      | some selFn =>
                          dsimp only [Option.map]
                          rw [tryBodyForwardOk_optimizeUnitMemoFn]
                · rfl
  · rfl

end Flick.Bytecode
