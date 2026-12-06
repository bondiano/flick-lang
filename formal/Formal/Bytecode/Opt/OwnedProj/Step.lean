import Formal.Bytecode.Opt.OwnedProj.Defs

/-!
# Entry Macro-Step Lemma for Owned Projection Unpacking (`pc = 0 -> 6`) (#981, Commit 4)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 600000 in
/-- At `pc = 0` of a function matching `ownedProjCandidate`, 6 pure steps in `bp`
(`.literal` -> `.dup` -> `.drop` -> `.construct` -> `.project` -> `.drop`) match
3 pure steps in `bp'` (`.literal` -> `.construct` -> `.unpackOwned ... 6`),
reaching the identical state `s6` at `pc = 6`. -/
theorem ownedProj_entry_macro {bp : BProgram}
    (hcan : canOptimizeOwnedProj bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : OwnedProjCand}
    (hs : StateSafe (IsOwnedProjMidPc bp) s)
    (hrest_s : FramesSafe (IsOwnedProjMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : ownedProjCandidate bf = some cand) :
    MacroCase bp (optimizeOwnedProj bp)
      (fun x y => x = y ∧ StateSafe (IsOwnedProjMidPc bp) x) s s := by
  let bp' := optimizeOwnedProj bp
  have hfn' : bp'.getFunction code = some (optimizeOwnedProjFn bf) := by
    rw [getFunction_optimizeOwnedProj hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne_t0b, hne_d0, _, _, _, _, _⟩ := ownedProjCandidate_spec hcand

  have hins0 : bp.instrAt code 0 = some (.literal cand.t0 cand.v0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'0 : bp'.instrAt code 0 = some (.literal cand.t0b cand.v0) := by
    simp [BProgram.instrAt, hfn', optimizeOwnedProjFn, hcand]
  have hins1 : bp.instrAt code 1 = some (.dup cand.t0 cand.t0b) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'1 : bp'.instrAt code 1 =
      some (.construct cand.objSlot cand.tag [cand.t0b] [] .cell none) := by
    simp [BProgram.instrAt, hfn', optimizeOwnedProjFn, hcand]
  have hins2 : bp.instrAt code 2 = some (.drop cand.t0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'2 : bp'.instrAt code 2 =
      some (.unpackOwned cand.objSlot none [(0, cand.d0)] 6) := by
    simp [BProgram.instrAt, hfn', optimizeOwnedProjFn, hcand]
  have hins3 : bp.instrAt code 3 =
      some (.construct cand.objSlot cand.tag [cand.t0b] [] .cell none) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.project cand.d0 cand.objSlot 0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins5 : bp.instrAt code 5 = some (.drop cand.objSlot) := by
    simp [BProgram.instrAt, hfn, hbf_code]

  -- Base steps 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 in `bp`
  let fr1b := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.t0 (litVal cand.v0)
  let s1b : State := { s with frames := fr1b :: rest }
  have hs1b : stepByteNoFuel bp s = .pure .op_literal s1b := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins0, stepInstr, stepOp, storeTop, s1b, fr1b]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
  have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
  have hfr1b_adv : { fr1b with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.t0 (litVal cand.v0) := by
    cases fr; rfl

  let fr2b := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.t0 (litVal cand.v0)).setLocal cand.t0b (litVal cand.v0)
  let s2b : State := { s with frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .instr_dup s2b := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s2b, fr2b]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.t0 (litVal cand.v0)).setLocal cand.t0b (litVal cand.v0) := by
    cases fr; rfl

  let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal cand.t0b (litVal cand.v0)
  let s3b : State := { s with frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_t0b,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s3b, fr3b]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ({ fr with pc := some (code, 4) } : Frame).setLocal cand.t0b (litVal cand.v0) := by
    cases fr; rfl

  let tagAlloc := s.heap.alloc (.tagged cand.tag 1 [litVal cand.v0] none)
  let fr4b := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.objSlot tagAlloc.2
  let s4b : State := { s with heap := tagAlloc.1, frames := fr4b :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .op_construct_with_dicts s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, stepOp, stepConstruct, List.append_nil, takeLocals,
               takeLocal_setLocal_self, List.length_cons, List.length_nil,
               storeTop, s4b, fr4b, tagAlloc]
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      ({ fr with pc := some (code, 5) } : Frame).setLocal cand.objSlot tagAlloc.2 := by
    cases fr; rfl

  have htag_get : tagAlloc.1.get s.heap.nextId =
      some ⟨1, .tagged cand.tag 1 [litVal cand.v0] none⟩ := by
    simp [tagAlloc, Heap.alloc, Heap.get]
  have htag_val : tagAlloc.2 = .obj s.heap.nextId := rfl

  let fr5b := (({ fr with pc := some (code, 5) } : Frame).setLocal
    cand.objSlot tagAlloc.2).setLocal cand.d0 (litVal cand.v0)
  let s5b : State := { s with heap := tagAlloc.1, frames := fr5b :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .op_project s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, stepOp, stepProject, getLocal_setLocal_self, htag_val, htag_get,
               List.getElem?_cons_zero, dupVal_litVal, storeTop, s5b, fr5b]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b, hm] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      (({ fr with pc := some (code, 6) } : Frame).setLocal
        cand.objSlot tagAlloc.2).setLocal cand.d0 (litVal cand.v0) := by
    cases fr; rfl

  let hAfterDrop := tagAlloc.1.dropVal dropFuelConst tagAlloc.2
  let fr6 := ({ fr with pc := some (code, 6) } : Frame).setLocal cand.d0 (litVal cand.v0)
  let s6 : State := { s with heap := hAfterDrop, frames := fr6 :: rest }
  have hs6b : stepByteNoFuel bp s5b = .pure .instr_drop s6 := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, hm, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_d0,
               takeLocal_setLocal_self, Option.map_some, s6, fr6, hAfterDrop]

  -- Optimized steps 0 -> 1 -> 2 -> 6 in `bp'`
  let fr1o := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.t0b (litVal cand.v0)
  let s1o : State := { s with frames := fr1o :: rest }
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1o := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, storeTop, s1o, fr1o]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1o : ¬ s1o.isTerminal := by rintro ⟨_, hout⟩; simp [s1o, hm] at hout
  have hfr1o_pc : fr1o.pc = some (code, 1) := rfl
  have hfr1o_adv : { fr1o with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.t0b (litVal cand.v0) := by
    cases fr; rfl

  let fr2o := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.objSlot tagAlloc.2
  let s2o : State := { s with heap := tagAlloc.1, frames := fr2o :: rest }
  have hs'2 : stepByteNoFuel bp' s1o = .pure .op_construct_with_dicts s2o := by
    simp only [stepByteNoFuel, stepNoFuel, s1o, hm, stepCode, hfr1o_pc, hins'1, hfr1o_adv,
               stepInstr, stepOp, stepConstruct, List.append_nil, takeLocals,
               takeLocal_setLocal_self, List.length_cons, List.length_nil,
               storeTop, s2o, fr2o, tagAlloc]
  have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o, hm] at hout
  have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
  have hfr2o_adv : { fr2o with pc := some (code, 3) } =
      ({ fr with pc := some (code, 3) } : Frame).setLocal cand.objSlot tagAlloc.2 := by
    cases fr; rfl

  have hs'3 : stepByteNoFuel bp' s2o = .pure .op_project s6 := by
    have hmapM : ([(0, cand.d0)] : List (Nat × Nat)).mapM
        (fun (fIdx, dSlot) =>
          if fIdx < 1 then ([litVal cand.v0] : List Val)[fIdx]?.map (fun v => (dSlot, v))
          else none) = some [(cand.d0, litVal cand.v0)] := rfl
    have hjump3 : jump ({ fr with pc := some (code, 3) } : Frame) 6 =
        { fr with pc := some (code, 6) } := by
      cases fr; rfl
    unfold stepByteNoFuel stepNoFuel
    simp only [s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv]
    simp only [stepInstr, stepFused, stepOpt, getLocal_setLocal_self, htag_val, htag_get]
    rw [hmapM]
    simp only [Option.isNone_none, List.all_cons, List.all_nil, isReuseTokenVal_litVal,
               Bool.not_false, Bool.and_self, ↓reduceIte, takeLocal_setLocal_self,
               List.foldl, dupVal_litVal, hjump3, s6, fr6, hAfterDrop, htag_val, hm]

  have hsafe6 : StateSafe (IsOwnedProjMidPc bp) s6 := by
    refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
    intro g hg
    simp only [s6, List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c₂ pc₂ hpc₂ ⟨hpc_mid, _⟩
      simp [fr6, Frame.setLocal] at hpc₂
      omega
    · exact hrest_s g hg
  exact .pure
    (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
      (.succ hnt4b hs5b (.succ hnt5b hs6b (.zero s6)))))))
    (.succ hnt hs'1 (.succ hnt1o hs'2 (.succ hnt2o hs'3 (.zero s6))))
    ⟨rfl, hsafe6⟩

end Flick.Bytecode
