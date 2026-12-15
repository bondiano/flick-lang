import Formal.Bytecode.Opt.ListGet.Defs

/-!
# Entry Macro-Step Lemma for Fused `List.get` + `Option` Match (`pc = 0 -> 5`) (`#1858`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem takeLocals_with_pc (f : Frame) (pcVal : Option (CodeId × Nat)) (ls : List Local) :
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
/-- At `pc = 0` of a function matching `listGetCandidate`, the base sequence
(`.intrinsic` -> `.matchBranch` -> `.drop` -> [`.literal v .unit` ->] `.jump 5`)
matches the single fused `.listGetBranch dst idx lst 5 4` step in `bp'`,
reaching the identical state `s5` at `pc = 5` (or halting identically on
`.invalidLocal`). -/
theorem listGet_entry_macro {bp : BProgram}
    (hcan : canOptimizeListGet bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : ListGetCand}
    (hs : StateSafe (IsListGetMidPc bp) s)
    (hrest_s : FramesSafe (IsListGetMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : listGetCandidate bf = some cand) :
    MacroCase bp (optimizeListGet bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsListGetMidPc bp) x)) s s := by
  let bp' := optimizeListGet bp
  have hfn' : bp'.getFunction code = some (optimizeListGetFn bf) := by
    rw [getFunction_optimizeListGet hcan code, hfn]; rfl
  obtain ⟨hcases, _⟩ := listGetCandidate_spec hcand

  have hins'0 : bp'.instrAt code 0 =
      some (.listGetBranch cand.dst cand.idx cand.lst 5 4) := by
    simp [BProgram.instrAt, hfn', optimizeListGetFn, hcand]

  -- Case-split on `takeLocals fr [cand.idx, cand.lst]`.
  cases htl : takeLocals fr [cand.idx, cand.lst] with
  | none =>
      have htl1 : takeLocals { fr with pc := some (code, 1) } [cand.idx, cand.lst] = none := by
        rw [takeLocals_with_pc, htl]; rfl
      have hins0 : bp.instrAt code 0 =
          some (.intrinsic cand.opt (.pure cand.id) [cand.idx, cand.lst]) := by
        rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]
      let sFault := ({ s with frames := { fr with pc := some (code, 1) } :: rest }).halt (.fault .invalidLocal)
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
      have htl1 : takeLocals { fr with pc := some (code, 1) } [cand.idx, cand.lst] =
          some (vs, { f1 with pc := some (code, 1) }) := by
        rw [takeLocals_with_pc, htl]; rfl
      have hins0 : bp.instrAt code 0 =
          some (.intrinsic cand.opt (.pure cand.id) [cand.idx, cand.lst]) := by
        rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]
      have hins1 : bp.instrAt code 1 = some (.matchBranch cand.opt cand.pat 2 4) := by
        rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]
      have hins2 : bp.instrAt code 2 = some (.drop cand.opt) := by
        rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]

      let h1 := s.heap.dropVals dropFuelConst vs
      let allocRes := h1.alloc (.tagged 0 1 [.bool true] none)
      let h3 := allocRes.1.dropVal dropFuelConst allocRes.2

      -- Base step 0: `.intrinsic cand.opt (.pure cand.id) [cand.idx, cand.lst]`
      let fr1b := ({ f1 with pc := some (code, 1) } : Frame).setLocal cand.opt .unit
      let s1b : State := { s with heap := h1, frames := fr1b :: rest }
      have hs1b : stepByteNoFuel bp s = .pure .intrinsic_pure s1b := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, stepIntrinsic, htl1, storeTop, s1b, fr1b, h1]
      have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
      have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
      have hfr1b_adv : { fr1b with pc := some (code, 2) } =
          ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt .unit := by
        cases f1; rfl

      -- Base step 1: `.matchBranch cand.opt cand.pat 2 4`
      let fr2b := ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt .unit
      let s2b : State := { s with heap := h3, frames := fr2b :: rest }
      have hs2b : stepByteNoFuel bp s1b = .pure .exit_branch_true s2b := by
        have hj2s : jump (({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt .unit) 2 =
            ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt .unit := by
          cases f1; rfl
        simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
                   stepInstr, stepFused, matchFlagVal, getLocal_setLocal_self, branchOn,
                   hj2s, s2b, fr2b, h3, allocRes, h1]
      have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
      have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
      have hfr2b_adv : { fr2b with pc := some (code, 3) } =
          ({ f1 with pc := some (code, 3) } : Frame).setLocal cand.opt .unit := by
        cases f1; rfl

      -- Base step 2: `.drop cand.opt`
      let fr3b : Frame := { f1 with pc := some (code, 3) }
      let s3b : State := { s with heap := h3, frames := fr3b :: rest }
      have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
        simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
                   stepInstr, takeLocal_setLocal_self, Heap.dropVal, s3b, fr3b]
      have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
      have hfr3b_pc : fr3b.pc = some (code, 3) := rfl

      rcases hcases with ⟨hdst_none, hcode⟩ | ⟨v, hdst_some, hcode⟩
      · -- Case `cand.dst = none`: step 3 is `.jump 5`
        have hins3 : bp.instrAt code 3 = some (.jump 5) := by
          simp [BProgram.instrAt, hfn, hcode]
        let fr5 : Frame := { f1 with pc := some (code, 5) }
        let s5 : State := { s with heap := h3, frames := fr5 :: rest }
        have hs4b : stepByteNoFuel bp s3b = .pure .exit_branch_true s5 := by
          have hj5 : jump ({ fr3b with pc := some (code, 4) } : Frame) 5 = fr5 := by
            cases f1; rfl
          simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3,
                     stepInstr, stepFused, stepOpt, hj5, s5]
        have ho0 : stepByteNoFuel bp' s = .pure .intrinsic_pure s5 := by
          have hj5 : jump ({ f1 with pc := some (code, 1) } : Frame) 5 = fr5 := by
            cases f1; rfl
          simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0, hdst_none,
                     stepInstr, stepFused, stepOpt, htl1, hj5, s5, h3, allocRes, h1]
        have hsafe5 : StateSafe (IsListGetMidPc bp) s5 := by
          refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
          intro g hg
          simp only [s5, List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro c₂ pc₂ hpc₂ ⟨⟨_, hle⟩, _⟩
            simp [fr5] at hpc₂
            omega
          · exact hrest_s g hg
        exact .pure
          (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b (.zero s5)))))
          (.succ hnt ho0 (.zero s5))
          ⟨rfl, Or.inr hsafe5⟩
      · -- Case `cand.dst = some v`: step 3 is `.literal v .unit`, step 4 is `.jump 5`
        have hins3 : bp.instrAt code 3 = some (.literal v .unit) := by
          simp [BProgram.instrAt, hfn, hcode]
        have hins4 : bp.instrAt code 4 = some (.jump 5) := by
          simp [BProgram.instrAt, hfn, hcode]
        let fr4b := ({ f1 with pc := some (code, 4) } : Frame).setLocal v .unit
        let s4b : State := { s with heap := h3, frames := fr4b :: rest }
        have hs4b : stepByteNoFuel bp s3b = .pure .op_literal s4b := by
          have hadv : { fr3b with pc := some (code, 4) } = { f1 with pc := some (code, 4) } := by
            cases f1; rfl
          simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hadv,
                     stepInstr, stepOp, storeTop, s4b, fr4b]
        have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
        have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
        let fr5 := ({ f1 with pc := some (code, 5) } : Frame).setLocal v .unit
        let s5 : State := { s with heap := h3, frames := fr5 :: rest }
        have hs5b : stepByteNoFuel bp s4b = .pure .exit_branch_true s5 := by
          have hj5 : jump ({ fr4b with pc := some (code, 5) } : Frame) 5 = fr5 := by
            cases f1; rfl
          simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4,
                     stepInstr, stepFused, stepOpt, hj5, s5]
        have ho0 : stepByteNoFuel bp' s = .pure .intrinsic_pure s5 := by
          have hj5 : jump ({ f1 with pc := some (code, 1) } : Frame) 5 =
              { f1 with pc := some (code, 5) } := by
            cases f1; rfl
          simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0, hdst_some,
                     stepInstr, stepFused, stepOpt, htl1, hj5, s5, fr5, h3, allocRes, h1]
        have hsafe5 : StateSafe (IsListGetMidPc bp) s5 := by
          refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
          intro g hg
          simp only [s5, List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro c₂ pc₂ hpc₂ ⟨⟨_, hle⟩, _⟩
            simp [fr5, Frame.setLocal] at hpc₂
            omega
          · exact hrest_s g hg
        exact .pure
          (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b
            (.succ hnt3b hs4b (.succ hnt4b hs5b (.zero s5))))))
          (.succ hnt ho0 (.zero s5))
          ⟨rfl, Or.inr hsafe5⟩

end Flick.Bytecode
