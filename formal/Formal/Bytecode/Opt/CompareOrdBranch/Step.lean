import Formal.Bytecode.Opt.CompareOrdBranch.Defs

/-!
# Entry Macro-Step Lemma for Fused 3-Way `PrimitiveCompare` + `Ordering` Match (`pc = 0 -> 7`) (`#1849`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem takeLocals_with_pc_co (f : Frame) (pcVal : Option (CodeId × Nat)) (ls : List Local) :
    takeLocals { f with pc := pcVal } ls =
      (takeLocals f ls).map (fun (vs, f1) => (vs, { f1 with pc := pcVal })) := by
  induction ls generalizing f with
  | nil => rfl
  | cons l ls ih =>
      simp only [takeLocals]
      have h1 : ({ f with pc := pcVal } : Frame).takeLocal l =
          (f.takeLocal l).map (fun (v, f1) => (v, { f1 with pc := pcVal })) := by
        cases f; simp only [Frame.takeLocal]; cases List.find? _ _ <;> rfl
      rw [h1]
      cases htl : f.takeLocal l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, f1⟩
          simp only [Option.map_some, ih f1]
          cases takeLocals f1 ls with
          | none => rfl
          | some q => rfl

set_option maxHeartbeats 600000 in
/-- At `pc = 0` of a function matching `compareOrdCandidate`, the base sequence
(`.intrinsic` -> `.matchBranch` -> `.drop` -> `.jump 7`) matches the single
fused `.compareOrdBranch left right 7 6 5` step in `bp'`, reaching the
identical state `s7` at `pc = 7` (or halting identically on `.invalidLocal`). -/
theorem compareOrd_entry_macro {bp : BProgram}
    (hcan : canOptimizeCompareOrd bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : CompareOrdCand}
    (hs : StateSafe (IsCompareOrdMidPc bp) s)
    (hrest_s : FramesSafe (IsCompareOrdMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : compareOrdCandidate bf = some cand) :
    MacroCase bp (optimizeCompareOrd bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsCompareOrdMidPc bp) x)) s s := by
  let bp' := optimizeCompareOrd bp
  have hfn' : bp'.getFunction code = some (optimizeCompareOrdFn bf) := by
    rw [getFunction_optimizeCompareOrd hcan code, hfn]; rfl
  obtain ⟨hcode, _⟩ := compareOrdCandidate_spec hcand

  have hins'0 : bp'.instrAt code 0 =
      some (.compareOrdBranch cand.left cand.right 7 6 5) := by
    simp [BProgram.instrAt, hfn', optimizeCompareOrdFn, hcand]

  cases htl : takeLocals fr [cand.left, cand.right] with
  | none =>
      have htl1 : takeLocals { fr with pc := some (code, 1) } [cand.left, cand.right] = none := by
        rw [takeLocals_with_pc_co, htl]; rfl
      have hins0 : bp.instrAt code 0 =
          some (.intrinsic cand.ord (.pure cand.id) [cand.left, cand.right]) := by
        simp [BProgram.instrAt, hfn, hcode]
      let sFault :=
        ({ s with frames := { fr with pc := some (code, 1) } :: rest }).halt (.fault .invalidLocal)
      have hb0 : stepByteNoFuel bp s = .pure .intrinsic_pure sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, htl1, IntrinsicKind.ruleName, sFault]
      have ho0 : stepByteNoFuel bp' s = .pure .intrinsic_pure sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, htl1, sFault]
      exact .pure (.succ hnt hb0 (.zero sFault)) (.succ hnt ho0 (.zero sFault))
        ⟨rfl, Or.inl ⟨.fault .invalidLocal, rfl⟩⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      have htl1 : takeLocals { fr with pc := some (code, 1) } [cand.left, cand.right] =
          some (vs, { f1 with pc := some (code, 1) }) := by
        rw [takeLocals_with_pc_co, htl]; rfl
      have hins0 : bp.instrAt code 0 =
          some (.intrinsic cand.ord (.pure cand.id) [cand.left, cand.right]) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins1 : bp.instrAt code 1 = some (.matchBranch cand.ord cand.pat1 2 4) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins2 : bp.instrAt code 2 = some (.drop cand.ord) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins3 : bp.instrAt code 3 = some (.jump 7) := by
        simp [BProgram.instrAt, hfn, hcode]

      let h1 := s.heap.dropVals dropFuelConst vs
      let allocRes := h1.alloc (.tagged 0 1 [.bool true] none)
      let h3 := allocRes.1.dropVal dropFuelConst allocRes.2

      let fr1b := ({ f1 with pc := some (code, 1) } : Frame).setLocal cand.ord .unit
      let s1b : State := { s with heap := h1, frames := fr1b :: rest }
      have hs1b : stepByteNoFuel bp s = .pure .intrinsic_pure s1b := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, stepIntrinsic, htl1, storeTop, s1b, fr1b, h1]
      have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
      have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
      have hfr1b_adv : { fr1b with pc := some (code, 2) } =
          ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.ord .unit := by
        cases f1; rfl

      let fr2b := ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.ord .unit
      let s2b : State := { s with heap := h3, frames := fr2b :: rest }
      have hs2b : stepByteNoFuel bp s1b = .pure .exit_branch_true s2b := by
        have hj2s : jump (({ f1 with pc := some (code, 2) } : Frame).setLocal cand.ord .unit) 2 =
            ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.ord .unit := by
          cases f1; rfl
        simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
                   stepInstr, stepFused, matchFlagVal, getLocal_setLocal_self, branchOn,
                   hj2s, s2b, fr2b, h3, allocRes, h1]
      have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
      have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
      have hfr2b_adv : { fr2b with pc := some (code, 3) } =
          ({ f1 with pc := some (code, 3) } : Frame).setLocal cand.ord .unit := by
        cases f1; rfl

      let fr3b : Frame := { f1 with pc := some (code, 3) }
      let s3b : State := { s with heap := h3, frames := fr3b :: rest }
      have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
        simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
                   stepInstr, takeLocal_setLocal_self, Heap.dropVal, s3b, fr3b]
      have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
      have hfr3b_pc : fr3b.pc = some (code, 3) := rfl

      let fr7 : Frame := { f1 with pc := some (code, 7) }
      let s7 : State := { s with heap := h3, frames := fr7 :: rest }
      have hs4b : stepByteNoFuel bp s3b = .pure .exit_branch_true s7 := by
        have hj7 : jump ({ fr3b with pc := some (code, 4) } : Frame) 7 = fr7 := by
          cases f1; rfl
        simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3,
                   stepInstr, stepFused, stepOpt, hj7, s7]
      have ho0 : stepByteNoFuel bp' s = .pure .intrinsic_pure s7 := by
        have hj7 : jump ({ f1 with pc := some (code, 1) } : Frame) 7 = fr7 := by
          cases f1; rfl
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, htl1, hj7, s7, h3, allocRes, h1]
      have hsafe7 : StateSafe (IsCompareOrdMidPc bp) s7 := by
        refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
        intro g hg
        simp only [s7, List.mem_cons] at hg
        rcases hg with rfl | hg
        · intro c₂ pc₂ hpc₂ ⟨⟨_, hle⟩, _⟩
          simp [fr7] at hpc₂
          omega
        · exact hrest_s g hg
      exact .pure
        (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b (.zero s7)))))
        (.succ hnt ho0 (.zero s7))
        ⟨rfl, Or.inr hsafe7⟩

end Flick.Bytecode
