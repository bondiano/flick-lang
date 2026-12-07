import Formal.Bytecode.Opt.ClosureSpec.Defs

/-!
# Entry Macro-Step Lemma for Closure Specialization (`pc = 0 -> 5`) (#981, Commit 2)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- At `pc = 0` of a specialized function, 5 pure steps in `bp`
(`.literal` -> `.dictionary` -> `.method` -> `.drop` -> `.closure`) match
3 pure steps in `bp'` (`.literal` -> `.dictionary` -> `.closureSpec ... 5`)
producing the exact same state `s5` at `pc = 5`. -/
theorem closureSpec_entry_macro {bp : BProgram}
    (hcan : canSpecializeClosures bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : ClosureSpecCand}
    (hs : StateSafe (IsClosureSpecMidPc bp) s)
    (hrest_s : FramesSafe (IsClosureSpecMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : closureSpecCandidate bp bf = some cand) :
    MacroCase bp (specializeClosures bp)
      (fun x y => x = y ∧ StateSafe (IsClosureSpecMidPc bp) x) s s := by
  let bp' := specializeClosures bp
  have hfn' : bp'.getFunction code = some (specializeClosureFn bp bf) := by
    rw [getFunction_specializeClosures hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne_md, hfn_tgt, _, _, _, _⟩ := closureSpecCandidate_spec hcand
  have hfn'_tgt : (bp'.getFunction cand.cTarget).isSome = true := by
    rw [specializeClosures_getFunction_isSome]; exact hfn_tgt
  have hins0 : bp.instrAt code 0 = some (.literal cand.vTmp cand.v) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'0 : bp'.instrAt code 0 = some (.literal cand.vTmp cand.v) := by
    simp [BProgram.instrAt, hfn', specializeClosureFn, hcand]
  have hins1 : bp.instrAt code 1 =
      some (.dictionary cand.dTmp [(cand.lbl, cand.vTmp, false)]) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'1 : bp'.instrAt code 1 =
      some (.dictionary cand.dTmp [(cand.lbl, cand.vTmp, false)]) := by
    simp [BProgram.instrAt, hfn', specializeClosureFn, hcand]
  have hins2 : bp.instrAt code 2 = some (.method cand.mTmp cand.dTmp cand.lbl) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'2 : bp'.instrAt code 2 =
      some (.closureSpec cand.dst cand.cTarget cand.cTarget [cand.dTmp] [] [] [(0, cand.lbl)] 5) := by
    simp [BProgram.instrAt, hfn', specializeClosureFn, hcand]
  have hins3 : bp.instrAt code 3 = some (.drop cand.dTmp) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.closure cand.dst cand.cTarget [cand.mTmp]) := by
    simp [BProgram.instrAt, hfn, hbf_code]

  let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.vTmp (litVal cand.v)
  let s1 : State := { s with frames := fr1 :: rest }
  have hs1 : stepByteNoFuel bp s = .pure .op_literal s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins0, stepInstr, stepOp, storeTop, s1, fr1]
    cases cand.v <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, storeTop, s1, fr1]
    cases cand.v <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
  have hfr1_pc : fr1.pc = some (code, 1) := rfl
  have hfr1_adv : { fr1 with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.vTmp (litVal cand.v) := by
    cases fr; rfl

  let dictAlloc := s.heap.alloc (.dict [(cand.lbl, false, litVal cand.v)])
  let fr2 := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.dTmp dictAlloc.2
  let s2 : State := { s with heap := dictAlloc.1, frames := fr2 :: rest }
  have hs2 : stepByteNoFuel bp s1 = .pure .op_dictionary s2 := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
               stepInstr, List.map, stepOp, DictEntry.ofSlot_local, takeLocals,
               takeLocal_setLocal_self, List.zip, List.zipWith, storeTop, s2, fr2, dictAlloc]
    cases s; dsimp only at hm; subst hm; rfl
  have hs'2 : stepByteNoFuel bp' s1 = .pure .op_dictionary s2 := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins'1, hfr1_adv,
               stepInstr, List.map, stepOp, DictEntry.ofSlot_local, takeLocals,
               takeLocal_setLocal_self, List.zip, List.zipWith, storeTop, s2, fr2, dictAlloc]
    cases s; dsimp only at hm; subst hm; rfl
  have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
  have hfr2_pc : fr2.pc = some (code, 2) := rfl
  have hfr2_adv : { fr2 with pc := some (code, 3) } =
      ({ fr with pc := some (code, 3) } : Frame).setLocal cand.dTmp dictAlloc.2 := by
    cases fr; rfl

  let hAfterDrop := dictAlloc.1.dropVal dropFuelConst dictAlloc.2
  let closAlloc := hAfterDrop.alloc (.closure cand.cTarget [litVal cand.v])
  let fr5 := ({ fr with pc := some (code, 5) } : Frame).setLocal cand.dst closAlloc.2
  let s5 : State := { s with heap := closAlloc.1, frames := fr5 :: rest }

  let fr3 := (({ fr with pc := some (code, 3) } : Frame).setLocal
    cand.dTmp dictAlloc.2).setLocal cand.mTmp (litVal cand.v)
  let s3 : State := { s with heap := dictAlloc.1, frames := fr3 :: rest }
  have hs3 : stepByteNoFuel bp s2 = .pure .op_method s3 := by
    have hdict_get : dictAlloc.1.get s.heap.nextId =
        some ⟨1, .dict [(cand.lbl, false, litVal cand.v)]⟩ := by
      simp [dictAlloc, Heap.alloc, Heap.get]
    have hdTmp_val : dictAlloc.2 = .obj s.heap.nextId := rfl
    simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2, hfr2_adv,
               stepInstr, stepOp, getLocal_setLocal_self, hdTmp_val, hdict_get,
               List.find?_cons, beq_self_eq_true, dupVal_litVal, storeTop, s3, fr3]
  have hnt3 : ¬ s3.isTerminal := by rintro ⟨_, hout⟩; simp [s3, hm] at hout
  have hfr3_pc : fr3.pc = some (code, 3) := rfl
  have hfr3_adv : { fr3 with pc := some (code, 4) } =
      (({ fr with pc := some (code, 4) } : Frame).setLocal
        cand.dTmp dictAlloc.2).setLocal cand.mTmp (litVal cand.v) := by
    cases fr; rfl

  let fr4 := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.mTmp (litVal cand.v)
  let s4 : State := { s with heap := hAfterDrop, frames := fr4 :: rest }
  have hs4 : stepByteNoFuel bp s3 = .pure .instr_drop s4 := by
    simp only [stepByteNoFuel, stepNoFuel, s3, hm, stepCode, hfr3_pc, hins3, hfr3_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_md,
               takeLocal_setLocal_self, Option.map_some, s4, fr4, hAfterDrop]
  have hnt4 : ¬ s4.isTerminal := by rintro ⟨_, hout⟩; simp [s4, hm] at hout
  have hfr4_pc : fr4.pc = some (code, 4) := rfl
  have hfr4_adv : { fr4 with pc := some (code, 5) } =
      ({ fr with pc := some (code, 5) } : Frame).setLocal cand.mTmp (litVal cand.v) := by
    cases fr; rfl

  have hs5 : stepByteNoFuel bp s4 = .pure .op_closure s5 := by
    simp only [stepByteNoFuel, stepNoFuel, s4, hm, stepCode, hfr4_pc, hins4, hfr4_adv,
               stepInstr, stepOp, takeLocals, takeLocal_setLocal_self,
               storeTop, s5, fr5, closAlloc]

  have hs'3 : stepByteNoFuel bp' s2 = .pure .op_closure s5 := by
    have hnr_tok : isReuseTokenVal dictAlloc.1 dictAlloc.2 = false :=
      isReuseTokenVal_alloc_dict s.heap _
    have hres_h : resolveHoisted dictAlloc.1 [dictAlloc.2] [(0, cand.lbl)] =
        some [litVal cand.v] :=
      resolveHoisted_singleton_dict s.heap cand.lbl (litVal cand.v)
    have hpart : partitionCaptures [dictAlloc.2] [] = some ([], [dictAlloc.2]) := rfl
    have hjump3 : jump ({ fr with pc := some (code, 3) } : Frame) 5 =
        { fr with pc := some (code, 5) } := by
      cases fr; rfl
    simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins'2, hfr2_adv,
               stepInstr, stepFused, stepOpt, takeLocals, takeLocal_setLocal_self,
               hfn'_tgt, poolGuardsOk, List.all_nil, List.all_cons, hnr_tok, Bool.not_false,
               Bool.and_self, ↓reduceIte, hpart, hres_h, List.foldl, dupVal_litVal,
               List.nil_append, (by decide : (5 == 0) = false), Bool.false_eq_true,
               hjump3, storeTop, s5, fr5, closAlloc, hAfterDrop]

  have hsafe5 : StateSafe (IsClosureSpecMidPc bp) s5 := by
    refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
    intro g hg
    simp only [s5, List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c₂ pc₂ hpc₂ ⟨hpc_mid, _⟩
      simp [fr5, Frame.setLocal] at hpc₂
      omega
    · exact hrest_s g hg
  exact .pure
    (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3 (.succ hnt3 hs4 (.succ hnt4 hs5 (.zero s5))))))
    (.succ hnt hs'1 (.succ hnt1 hs'2 (.succ hnt2 hs'3 (.zero s5))))
    ⟨rfl, hsafe5⟩

end Flick.Bytecode
