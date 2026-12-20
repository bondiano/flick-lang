import Formal.Bytecode.Opt.ShortApply.Defs

/-!
# Straight-Line Scalar Integer Tail Handler Pass Definitions (`#981`, Commit 5)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Rewrites unary dictionary-free `BInstr.perform` sites to `BInstr.performScalar`. -/
def optimizeScalarInstr : BInstr → BInstr
  | .perform dst effect op [] [arg] => .performScalar dst effect op arg
  | other => other

def optimizeScalarFn (bf : BFunction) : BFunction :=
  { bf with code := bf.code.map optimizeScalarInstr }

/-- True when `instr` does not already use Commit-6 instructions. -/
def isPreScalar : BInstr → Bool
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

def canOptimizeScalar (bp : BProgram) : Bool :=
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreScalar)

/-- Rewrites unary dictionary-free `perform` instructions across `bp` to
`performScalar`, which evaluates straight-line scalar integer `OpClass.tail`
handler arms with folded `Int` captures in registers and falls back to
`perform` on any guard miss. -/
def optimizeScalarHandlers (bp : BProgram) : BProgram :=
  if canOptimizeScalar bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeScalarFn bf) }
  else bp

@[simp]
theorem shell_optimizeScalarHandlers (bp : BProgram) :
    (optimizeScalarHandlers bp).shell = bp.shell := by
  unfold optimizeScalarHandlers
  split
  · simp [BProgram.shell, optimizeScalarFn, List.map_map]
  · rfl

theorem getFunction_optimizeScalarHandlers {bp : BProgram}
    (hcan : canOptimizeScalar bp = true) (code : CodeId) :
    (optimizeScalarHandlers bp).getFunction code =
      (bp.getFunction code).map optimizeScalarFn := by
  simp only [optimizeScalarHandlers, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem instrAt_optimizeScalarHandlers {bp : BProgram}
    (hcan : canOptimizeScalar bp = true) (code : CodeId) (pc : Nat) :
    (optimizeScalarHandlers bp).instrAt code pc =
      (bp.instrAt code pc).map optimizeScalarInstr := by
  unfold BProgram.instrAt
  rw [getFunction_optimizeScalarHandlers hcan]
  cases bp.getFunction code with
  | none => rfl
  | some bf => simp [optimizeScalarFn]

theorem instr_isPreScalar {bp : BProgram} (hcan : canOptimizeScalar bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreScalar i = true := by
  unfold canOptimizeScalar at hcan
  simp only [Bool.and_eq_true] at hcan
  obtain ⟨_, hallFns⟩ := hcan
  unfold BProgram.instrAt BProgram.getFunction at hins
  cases hfnd : bp.functions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.functions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hallFns) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

theorem scalarArmNum_spec {bf : BFunction} {num : Nat}
    (h : scalarArmNum bf = some num) :
    bf.params = 2 ∧ bf.code = [.projectOwned 2 0 0, .drop 2, .neg 3 num 1, .ret 3] := by
  unfold scalarArmNum at h
  split at h
  · rename_i hp
    split at h
    · rename_i num' heq
      injection h with hnum; subst hnum
      exact ⟨eq_of_beq hp, heq⟩
    · contradiction
  · contradiction

theorem optimizeScalarInstr_eq_or (i : BInstr) :
    optimizeScalarInstr i = i ∨
      ∃ d e o a, i = .perform d e o [] [a] ∧ optimizeScalarInstr i = .performScalar d e o a := by
  cases i with
  | perform d e o dicts args =>
      cases dicts with
      | cons _ _ => exact .inl rfl
      | nil =>
          cases args with
          | nil => exact .inl rfl
          | cons a as =>
              cases as with
              | cons _ _ => exact .inl rfl
              | nil => exact .inr ⟨d, e, o, a, rfl, rfl⟩
  | _ => exact .inl rfl

theorem scalarArmNum_optimizeScalarFn (bf : BFunction) :
    scalarArmNum (optimizeScalarFn bf) = scalarArmNum bf := by
  unfold scalarArmNum optimizeScalarFn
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
                          rcases optimizeScalarInstr_eq_or i0 with e0 | ⟨_, _, _, _, _, e0⟩
                          · rw [e0] at h0; subst h0
                            rcases optimizeScalarInstr_eq_or i1 with e1 | ⟨_, _, _, _, _, e1⟩
                            · rw [e1] at h1; subst h1
                              rcases optimizeScalarInstr_eq_or i2 with e2 | ⟨_, _, _, _, _, e2⟩
                              · rw [e2] at h2; subst h2
                                rcases optimizeScalarInstr_eq_or i3 with e3 | ⟨_, _, _, _, _, e3⟩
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

theorem scalarPerformFast_optimizeScalarHandlers {bp : BProgram}
    (hcan : canOptimizeScalar bp = true) (sBase : State)
    (f : Frame) (rest : List Frame) (dst effect op arg : Nat) :
    scalarPerformFast (optimizeScalarHandlers bp) sBase f rest dst effect op arg =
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
          rename_i cid
          dsimp only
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
                  dsimp only
                  split
                  · rfl
                  · rw [getFunction_optimizeScalarHandlers hcan]
                    cases bp.getFunction armCode with
                    | none => rfl
                    | some armFn =>
                        dsimp only [Option.map]
                        rw [scalarArmNum_optimizeScalarFn]

theorem heap_get_incRc_self {h : Heap} {cid : ObjId} {e : HeapEntry}
    (hg : h.get cid = some e) :
    (h.incRc cid).get cid = some ⟨e.rc + 1, e.obj⟩ := by
  unfold Heap.incRc
  rw [hg]
  simp [Heap.set, Heap.get]

/-- Witness unpacked from `scalarPerformFast bp sBase f rest dst effect op arg = some sFast`. -/
structure ScalarFastHit (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dst effect op arg : Nat) (sFast : State) where
  x : Int
  f1 : Frame
  above : List Frame
  hFrame : Frame
  below : List Frame
  act : Activation
  iop : InstalledOp
  cid : ObjId
  rc : Nat
  armCode : CodeId
  c0 : Int
  armFn : BFunction
  num : Nat
  htake : f.takeLocal arg = some (.int x, f1)
  hfind : findHandlerFrame sBase effect op [] (f1 :: rest) = some (above, hFrame, below, act, iop)
  hcls : iop.cls = .tail
  hfnv : iop.fnVal = .obj cid
  hget : sBase.heap.get cid = some ⟨rc, .closure armCode [.int c0]⟩
  harm : bp.getFunction armCode = some armFn
  hnum : scalarArmNum armFn = some num
  hsFast : sFast =
    { sBase with
      mode := .running
      heap := (sBase.heap.dupVal dropFuelConst (.obj cid)).dropVal dropFuelConst (.obj cid)
      currentEvidence := f1.evidence
      frames := f1.setLocal dst (.int (-x)) :: rest }

theorem scalarPerformFast_spec {bp : BProgram} {sBase : State} {f : Frame} {rest : List Frame}
    {dst effect op arg : Nat} {sFast : State}
    (hfast : scalarPerformFast bp sBase f rest dst effect op arg = some sFast) :
    Nonempty (ScalarFastHit bp sBase f rest dst effect op arg sFast) := by
  unfold scalarPerformFast at hfast
  cases ht : f.takeLocal arg with
  | none => rw [ht] at hfast; nomatch hfast
  | some p =>
      rcases p with ⟨vArg, f1⟩
      cases vArg <;> (rw [ht] at hfast; try contradiction)
      rename_i x
      dsimp only at hfast
      cases hf : findHandlerFrame sBase effect op [] (f1 :: rest) with
      | none => rw [hf] at hfast; contradiction
      | some hit =>
          rcases hit with ⟨above, hFrame, below, act, iop⟩
          rw [hf] at hfast; dsimp only at hfast
          cases hc : iop.cls <;> (rw [hc] at hfast; try contradiction)
          cases hv : iop.fnVal <;> (rw [hv] at hfast; try contradiction)
          rename_i cid
          dsimp only at hfast
          cases hg : sBase.heap.get cid with
          | none => rw [hg] at hfast; contradiction
          | some entry =>
              rcases entry with ⟨rc, obj⟩
              cases obj <;> (rw [hg] at hfast; try contradiction)
              rename_i armCode caps
              cases caps with
              | nil => contradiction
              | cons cap0 capRest =>
                  cases cap0 <;> try contradiction
                  rename_i c0
                  cases capRest with
                  | cons _ _ => nomatch hfast
                  | nil =>
                      dsimp only at hfast
                      cases hrc : (rc == 0) with
                      | true => rw [hrc] at hfast; simp at hfast
                      | false =>
                          rw [hrc] at hfast; simp only [Bool.false_eq_true, ↓reduceIte] at hfast
                          cases ha : bp.getFunction armCode with
                          | none => rw [ha] at hfast; nomatch hfast
                          | some armFn =>
                              rw [ha] at hfast; dsimp only at hfast
                              cases hn : scalarArmNum armFn with
                              | none => rw [hn] at hfast; nomatch hfast
                              | some num =>
                                  rw [hn] at hfast; injection hfast with hsEq
                                  exact ⟨⟨x, f1, above, hFrame, below, act, iop, cid, rc, armCode,
                                    c0, armFn, num, ht, hf, hc, hv, hg, ha, hn, hsEq.symm⟩⟩

end Flick.Bytecode
