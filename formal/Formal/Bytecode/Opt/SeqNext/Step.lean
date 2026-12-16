import Formal.Bytecode.Opt.SeqNext.Defs

/-!
# Entry Macro-Step Lemma for Fused `SeqNext` + Match (`pc = 0 -> 5`) (`#2112`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem takeLocal_with_pc_sn (f : Frame) (pcVal : Option (CodeId × Nat)) (l : Local) :
    ({ f with pc := pcVal } : Frame).takeLocal l =
      (f.takeLocal l).map (fun (v, f1) => (v, { f1 with pc := pcVal })) := by
  cases f; simp only [Frame.takeLocal]; cases List.find? _ _ <;> rfl

/-- Shared suffix simulation from `s1b` (right after `.seqNext` stored `resVal` in
`cand.opt`, updating `s` to `sAfterIter`) through `.matchBranch` -> `.drop` ->
[`.literal v .unit` ->] `.jump 5` to `s5`. -/
private theorem seqNext_suffix_macro {bp : BProgram}
    {s sAfterIter : State} {f1 : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : SeqNextCand} {resVal : Val}
    (hs : StateSafe (IsSeqNextMidPc bp) s)
    (hrest_s : FramesSafe (IsSeqNextMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hmA : sAfterIter.mode = .running)
    (hcontsA : sAfterIter.continuations = s.continuations)
    (hfibersA : sAfterIter.fibers = s.fibers)
    (hfn : bp.getFunction code = some bf)
    (hcases : (cand.dst = none ∧
      bf.code = .seqNext cand.opt cand.iter
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .jump 5
        :: .drop cand.opt
        :: cand.rest) ∨
     (∃ v, cand.dst = some v ∧
      bf.code = .seqNext cand.opt cand.iter
        :: .matchBranch cand.opt cand.pat 2 4
        :: .drop cand.opt
        :: .literal v .unit
        :: .jump 5
        :: cand.rest))
    (hs1b : stepByteNoFuel bp s = .pure .op_seq_next
      { sAfterIter with frames := (({ f1 with pc := some (code, 1) } : Frame).setLocal cand.opt resVal) :: rest })
    (ho0 : ∀ (s5 : State),
      let allocRes := sAfterIter.heap.alloc (.tagged 0 1 [.bool true] none)
      let h3 := (allocRes.1.dropVal dropFuelConst allocRes.2).dropVal dropFuelConst resVal
      let fr5 := match cand.dst with
        | none => { f1 with pc := some (code, 5) }
        | some v => ({ f1 with pc := some (code, 5) } : Frame).setLocal v .unit
      s5 = { sAfterIter with heap := h3, frames := fr5 :: rest } →
      stepByteNoFuel (optimizeSeqNext bp) s = .pure .op_seq_next s5) :
    MacroCase bp (optimizeSeqNext bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsSeqNextMidPc bp) x)) s s := by
  have hins1 : bp.instrAt code 1 = some (.matchBranch cand.opt cand.pat 2 4) := by
    rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]
  have hins2 : bp.instrAt code 2 = some (.drop cand.opt) := by
    rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]

  let allocRes := sAfterIter.heap.alloc (.tagged 0 1 [.bool true] none)
  let h2 := allocRes.1.dropVal dropFuelConst allocRes.2
  let h3 := h2.dropVal dropFuelConst resVal

  let fr1b := ({ f1 with pc := some (code, 1) } : Frame).setLocal cand.opt resVal
  let s1b : State := { sAfterIter with frames := fr1b :: rest }
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hmA] at hout
  have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
  have hfr1b_adv : { fr1b with pc := some (code, 2) } =
      ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt resVal := by
    cases f1; rfl

  let fr2b := ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt resVal
  let s2b : State := { sAfterIter with heap := h2, frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .exit_branch_true s2b := by
    have hj2s : jump (({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt resVal) 2 =
        ({ f1 with pc := some (code, 2) } : Frame).setLocal cand.opt resVal := by
      cases f1; rfl
    simp only [stepByteNoFuel, stepNoFuel, s1b, hmA, stepCode, hfr1b_pc, hins1, hfr1b_adv,
               stepInstr, stepFused, matchFlagVal, getLocal_setLocal_self, branchOn,
               hj2s, s2b, fr2b, h2, allocRes]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hmA] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      ({ f1 with pc := some (code, 3) } : Frame).setLocal cand.opt resVal := by
    cases f1; rfl

  let fr3b : Frame := { f1 with pc := some (code, 3) }
  let s3b : State := { sAfterIter with heap := h3, frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hmA, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, takeLocal_setLocal_self, s3b, fr3b, h3]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hmA] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl

  have hmsA : ModeSafe (IsSeqNextMidPc bp) sAfterIter.mode := by rw [hmA, ← hm]; exact hs.mode
  have hcsA : ∀ p ∈ sAfterIter.continuations, ContSafe (IsSeqNextMidPc bp) p.2 := by
    rw [hcontsA]; exact hs.conts
  have hfbsA : ∀ fb ∈ sAfterIter.fibers, FramesSafe (IsSeqNextMidPc bp) fb.frames := by
    rw [hfibersA]; exact hs.fibers

  rcases hcases with ⟨hdst_none, hcode⟩ | ⟨v, hdst_some, hcode⟩
  · have hins3 : bp.instrAt code 3 = some (.jump 5) := by
      simp [BProgram.instrAt, hfn, hcode]
    let fr5 : Frame := { f1 with pc := some (code, 5) }
    let s5 : State := { sAfterIter with heap := h3, frames := fr5 :: rest }
    have hs4b : stepByteNoFuel bp s3b = .pure .exit_branch_true s5 := by
      have hj5 : jump ({ fr3b with pc := some (code, 4) } : Frame) 5 = fr5 := by
        cases f1; rfl
      simp only [stepByteNoFuel, stepNoFuel, s3b, hmA, stepCode, hfr3b_pc, hins3,
                 stepInstr, stepFused, stepOpt, hj5, s5]
    have ho0' : stepByteNoFuel (optimizeSeqNext bp) s = .pure .op_seq_next s5 :=
      ho0 s5 (by simp [s5, fr5, hdst_none, h3, h2, allocRes])
    have hsafe5 : StateSafe (IsSeqNextMidPc bp) s5 := by
      refine ⟨?_, hmsA, hcsA, hfbsA⟩
      intro g hg; simp only [s5, List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro c₂ pc₂ hpc₂ ⟨⟨_, hle⟩, _⟩; simp [fr5] at hpc₂; omega
      · exact hrest_s g hg
    exact .pure
      (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b (.zero s5)))))
      (.succ hnt ho0' (.zero s5))
      ⟨rfl, Or.inr hsafe5⟩
  · have hins3 : bp.instrAt code 3 = some (.literal v .unit) := by
      simp [BProgram.instrAt, hfn, hcode]
    have hins4 : bp.instrAt code 4 = some (.jump 5) := by
      simp [BProgram.instrAt, hfn, hcode]
    let fr4b := ({ f1 with pc := some (code, 4) } : Frame).setLocal v .unit
    let s4b : State := { sAfterIter with heap := h3, frames := fr4b :: rest }
    have hs4b : stepByteNoFuel bp s3b = .pure .op_literal s4b := by
      have hadv : { fr3b with pc := some (code, 4) } = { f1 with pc := some (code, 4) } := by
        cases f1; rfl
      simp only [stepByteNoFuel, stepNoFuel, s3b, hmA, stepCode, hfr3b_pc, hins3, hadv,
                 stepInstr, stepOp, storeTop, s4b, fr4b]
    have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hmA] at hout
    have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
    let fr5 := ({ f1 with pc := some (code, 5) } : Frame).setLocal v .unit
    let s5 : State := { sAfterIter with heap := h3, frames := fr5 :: rest }
    have hs5b : stepByteNoFuel bp s4b = .pure .exit_branch_true s5 := by
      have hj5 : jump ({ fr4b with pc := some (code, 5) } : Frame) 5 = fr5 := by
        cases f1; rfl
      simp only [stepByteNoFuel, stepNoFuel, s4b, hmA, stepCode, hfr4b_pc, hins4,
                 stepInstr, stepFused, stepOpt, hj5, s5]
    have ho0' : stepByteNoFuel (optimizeSeqNext bp) s = .pure .op_seq_next s5 :=
      ho0 s5 (by simp [s5, fr5, hdst_some, h3, h2, allocRes])
    have hsafe5 : StateSafe (IsSeqNextMidPc bp) s5 := by
      refine ⟨?_, hmsA, hcsA, hfbsA⟩
      intro g hg; simp only [s5, List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro c₂ pc₂ hpc₂ ⟨⟨_, hle⟩, _⟩; simp [fr5, Frame.setLocal] at hpc₂; omega
      · exact hrest_s g hg
    exact .pure
      (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b
        (.succ hnt3b hs4b (.succ hnt4b hs5b (.zero s5))))))
      (.succ hnt ho0' (.zero s5))
      ⟨rfl, Or.inr hsafe5⟩

set_option maxHeartbeats 600000 in
/-- At `pc = 0` of a function matching `seqNextCandidate`, the base sequence
(`.seqNext` -> `.matchBranch` -> `.drop` -> [`.literal v .unit` ->] `.jump 5`)
matches the single fused `.seqNextBranch dst iter 5 4 5` step in `bp'`,
reaching the identical state `s5` at `pc = 5` (or halting identically on
`.invalidLocal` / `.typeError`). -/
theorem seqNext_entry_macro {bp : BProgram}
    (hcan : canOptimizeSeqNext bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : SeqNextCand}
    (hs : StateSafe (IsSeqNextMidPc bp) s)
    (hrest_s : FramesSafe (IsSeqNextMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : seqNextCandidate bf = some cand) :
    MacroCase bp (optimizeSeqNext bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsSeqNextMidPc bp) x)) s s := by
  let bp' := optimizeSeqNext bp
  have hfn' : bp'.getFunction code = some (optimizeSeqNextFn bf) := by
    rw [getFunction_optimizeSeqNext hcan code, hfn]; rfl
  obtain ⟨hcases, _⟩ := seqNextCandidate_spec hcand

  have hins0 : bp.instrAt code 0 = some (.seqNext cand.opt cand.iter) := by
    rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;> simp [BProgram.instrAt, hfn, hcode]
  have hins'0 : bp'.instrAt code 0 = some (.seqNextBranch cand.dst cand.iter 5 4 5) := by
    simp [BProgram.instrAt, hfn', optimizeSeqNextFn, hcand]

  cases htl : fr.takeLocal cand.iter with
  | none =>
      have htl1 : ({ fr with pc := some (code, 1) } : Frame).takeLocal cand.iter = none := by
        rw [takeLocal_with_pc_sn, htl]; rfl
      let sFault := ({ s with frames := { fr with pc := some (code, 1) } :: rest }).halt (.fault .invalidLocal)
      have hb0 : stepByteNoFuel bp s = .pure .op_seq_next sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, htl1, sFault]
      have ho0 : stepByteNoFuel bp' s = .pure .op_seq_next sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, htl1, sFault]
      exact .pure (.succ hnt hb0 (.zero sFault)) (.succ hnt ho0 (.zero sFault))
        ⟨rfl, Or.inl ⟨.fault .invalidLocal, rfl⟩⟩
  | some p =>
      rcases p with ⟨v, f1⟩
      have htl1 : ({ fr with pc := some (code, 1) } : Frame).takeLocal cand.iter =
          some (v, { f1 with pc := some (code, 1) }) := by
        rw [takeLocal_with_pc_sn, htl]; rfl
      cases hv : v with
      | iter iid =>
          subst hv
          let sBase : State := { s with frames := { fr with pc := some (code, 1) } :: rest }
          cases hgi : s.iters.find? (fun it => it.id == iid) with
          | none =>
              let sFault := sBase.halt (.fault .typeError)
              have hb0 : stepByteNoFuel bp s = .pure .op_seq_next sFault := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                           stepInstr, stepOp, htl1, State.getIter, hgi, sFault, sBase]
              have ho0 : stepByteNoFuel bp' s = .pure .op_seq_next sFault := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                           stepInstr, stepFused, stepOpt, htl1, State.getIter, hgi, sFault, sBase]
              exact .pure (.succ hnt hb0 (.zero sFault)) (.succ hnt ho0 (.zero sFault))
                ⟨rfl, Or.inl ⟨.fault .typeError, rfl⟩⟩
          | some it =>
              rcases it with ⟨itId, elems⟩
              cases elems with
              | nil =>
                  let allocN := sBase.heap.alloc (.tagged 0 0 [] none)
                  let sAfter : State := { sBase with heap := allocN.1 }
                  have hs1b : stepByteNoFuel bp s = .pure .op_seq_next
                      { sAfter with frames :=
                        (({ f1 with pc := some (code, 1) } : Frame).setLocal cand.opt allocN.2) :: rest } := by
                    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                               stepInstr, stepOp, htl1, State.getIter, hgi, storeTop, sAfter, sBase, allocN]
                  exact seqNext_suffix_macro (sAfterIter := sAfter) (f1 := f1) (resVal := allocN.2)
                    hs hrest_s hnt hm hm rfl rfl hfn hcases hs1b fun s5 hs5 => by
                    have hj5 : jump ({ f1 with pc := some (code, 1) } : Frame) 5 =
                        { f1 with pc := some (code, 5) } := by cases f1; rfl
                    subst hs5
                    change stepByteNoFuel bp' s = _
                    cases hdst : cand.dst <;>
                      simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0, hdst,
                                 stepInstr, stepFused, stepOpt, htl1, State.getIter, hgi, hj5, sAfter, sBase, allocN]
              | cons elem vs =>
                  let allocS := sBase.heap.alloc (.tagged 1 1 [elem] none)
                  let sAfter : State := { sBase.setIter ⟨iid, vs⟩ with heap := allocS.1 }
                  have hs1b : stepByteNoFuel bp s = .pure .op_seq_next
                      { sAfter with frames :=
                        (({ f1 with pc := some (code, 1) } : Frame).setLocal cand.opt allocS.2) :: rest } := by
                    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                               stepInstr, stepOp, htl1, State.getIter, hgi, storeTop, sAfter, sBase, allocS]
                  have hmA : sAfter.mode = .running := hm
                  exact seqNext_suffix_macro (sAfterIter := sAfter) (f1 := f1) (resVal := allocS.2)
                    hs hrest_s hnt hm hmA rfl rfl hfn hcases hs1b fun s5 hs5 => by
                    have hj5 : jump ({ f1 with pc := some (code, 1) } : Frame) 5 =
                        { f1 with pc := some (code, 5) } := by cases f1; rfl
                    subst hs5
                    change stepByteNoFuel bp' s = _
                    cases hdst : cand.dst <;>
                      simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0, hdst,
                                 stepInstr, stepFused, stepOpt, htl1, State.getIter, hgi, hj5, sAfter, sBase, allocS]
      | _ =>
          let sBase : State := { s with frames := { fr with pc := some (code, 1) } :: rest }
          let sFault := ({ sBase with heap := sBase.heap.dropVal dropFuelConst v }).halt (.fault .typeError)
          have hb0 : stepByteNoFuel bp s = .pure .op_seq_next sFault := by
            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                       stepInstr, stepOp, htl1, hv, sBase, sFault]
          have ho0 : stepByteNoFuel bp' s = .pure .op_seq_next sFault := by
            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                       stepInstr, stepFused, stepOpt, htl1, hv, sBase, sFault]
          exact .pure (.succ hnt hb0 (.zero sFault)) (.succ hnt ho0 (.zero sFault))
            ⟨rfl, Or.inl ⟨.fault .typeError, rfl⟩⟩

end Flick.Bytecode
