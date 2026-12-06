import Formal.Bytecode.Opt.ShortApply.Defs

/-!
# Entry Macro-Step Lemma for Short Pure Application Splicing (`pc = 0 -> 7`) (#981, Commit 3)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 800000 in
/-- Entry macro-step (`pc = 0 -> 7`) for `shortApplyCandidate` covering both
guard hit and guard fallback. -/
theorem shortApply_entry_macro {bp : BProgram}
    (hcan : canInlineShortApplies bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : ShortApplyCand}
    (hs : StateSafe (IsShortApplyMidPc bp) s)
    (hrest_s : FramesSafe (IsShortApplyMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : shortApplyCandidate bp bf = some cand) :
    MacroCase bp (inlineShortApplies bp)
      (fun x y => x = y ∧ StateSafe (IsShortApplyMidPc bp) x) s s := by
  let bp' := inlineShortApplies bp
  have hfn' : bp'.getFunction code = some (inlineShortApplyFn bp bf) := by
    rw [getFunction_inlineShortApplies hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne_t1_t0, hne_x_t1, hne_x_f, hid, _, _, _, _, _, _⟩ :=
    shortApplyCandidate_spec hcand
  obtain ⟨calleeSlots, hcallee⟩ := isShortIdentityClosure_spec hid
  have hfn'_tgt : (bp'.getFunction cand.calleeCode).isSome = true := by
    rw [inlineShortApplies_getFunction_isSome, hcallee]; rfl
  have hshell_callee : bp.shell.getFunction cand.calleeCode =
      some { params := [0, 1], body := default } := by
    rw [shell_getFunction_eq, hcallee]; rfl
  have hshell_eq : bp'.shell = bp.shell := inlineShortApplies_shell bp

  have hins0 : bp.instrAt code 0 = some (.closure cand.fSlot cand.calleeCode []) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'0 : bp'.instrAt code 0 = some (.closure cand.fSlot cand.calleeCode []) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins1 : bp.instrAt code 1 = some (.literal cand.t0 cand.v) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'1 : bp'.instrAt code 1 = some (.literal cand.xSlot cand.v) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins2 : bp.instrAt code 2 = some (.dup cand.t0 cand.t1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'2 : bp'.instrAt code 2 =
      some (.guardInlined (some (cand.fSlot, cand.calleeCode)) 6) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins3 : bp.instrAt code 3 = some (.drop cand.t0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'3 : bp'.instrAt code 3 = some (.drop cand.fSlot) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins4 : bp.instrAt code 4 = some (.dup cand.t1 cand.xSlot) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'4 : bp'.instrAt code 4 = some (.move cand.dst cand.xSlot) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins5 : bp.instrAt code 5 = some (.drop cand.t1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'5 : bp'.instrAt code 5 = some (.jump 7) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]
  have hins6 : bp.instrAt code 6 = some (.apply cand.dst cand.fSlot cand.xSlot) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins'6 : bp'.instrAt code 6 = some (.apply cand.dst cand.fSlot cand.xSlot) := by
    simp [BProgram.instrAt, hfn', inlineShortApplyFn, hcand]

  -- Step 0 -> 1 in both bp and bp': `.closure cand.fSlot cand.calleeCode []`
  let closAlloc := s.heap.alloc (.closure cand.calleeCode [])
  let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.fSlot closAlloc.2
  let s1 : State := { s with heap := closAlloc.1, frames := fr1 :: rest }
  have hs1 : stepByteNoFuel bp s = .pure .op_closure s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins0, stepInstr, stepOp, takeLocals, storeTop, s1, fr1, closAlloc]
  have hs'1 : stepByteNoFuel bp' s = .pure .op_closure s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, takeLocals, storeTop, s1, fr1, closAlloc]
  have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
  have hfr1_pc : fr1.pc = some (code, 1) := rfl
  have hfr1_adv : { fr1 with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.fSlot closAlloc.2 := by
    cases fr; rfl

  -- Base steps 1 -> 2 -> 3 -> 4 -> 5 -> 6 in `bp`
  let fr2b := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.t0 (litVal cand.v)
  let s2b : State := { s with heap := closAlloc.1, frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1 = .pure .op_literal s2b := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
               stepInstr, stepOp, storeTop, s2b, fr2b]
    cases cand.v <;> rfl
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.t0 (litVal cand.v) := by
    cases fr; rfl

  let fr3b := ((({ fr with pc := some (code, 3) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.t0 (litVal cand.v)).setLocal cand.t1 (litVal cand.v)
  let s3b : State := { s with heap := closAlloc.1, frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_dup s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s3b, fr3b]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ((({ fr with pc := some (code, 4) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.t0 (litVal cand.v)).setLocal
        cand.t1 (litVal cand.v) := by
    cases fr; rfl

  let fr4b := (({ fr with pc := some (code, 4) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.t1 (litVal cand.v)
  let s4b : State := { s with heap := closAlloc.1, frames := fr4b :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .instr_drop s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_t1_t0,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s4b, fr4b]
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      (({ fr with pc := some (code, 5) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.t1 (litVal cand.v) := by
    cases fr; rfl

  let fr5b := ((({ fr with pc := some (code, 5) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.t1 (litVal cand.v)).setLocal cand.xSlot (litVal cand.v)
  let s5b : State := { s with heap := closAlloc.1, frames := fr5b :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .instr_dup s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s5b, fr5b]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b, hm] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      ((({ fr with pc := some (code, 6) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.t1 (litVal cand.v)).setLocal
        cand.xSlot (litVal cand.v) := by
    cases fr; rfl

  let fr6 := (({ fr with pc := some (code, 6) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v)
  let s6 : State := { s with heap := closAlloc.1, frames := fr6 :: rest }
  have hs6 : stepByteNoFuel bp s5b = .pure .instr_drop s6 := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, hm, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_x_t1,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s6, fr6]
  have hnt6 : ¬ s6.isTerminal := by rintro ⟨_, hout⟩; simp [s6, hm] at hout
  have hfr6_pc : fr6.pc = some (code, 6) := rfl

  -- Optimized step 1 -> 2 in `bp'`: `.literal cand.xSlot cand.v`
  let fr2o := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v)
  let s2o : State := { s with heap := closAlloc.1, frames := fr2o :: rest }
  have hs'2 : stepByteNoFuel bp' s1 = .pure .op_literal s2o := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins'1, hfr1_adv,
               stepInstr, stepOp, storeTop, s2o, fr2o]
    cases cand.v <;> rfl
  have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o, hm] at hout
  have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
  have hfr2o_adv : { fr2o with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v) := by
    cases fr; rfl

  have hclos_get : closAlloc.1.get s.heap.nextId =
      some ⟨1, .closure cand.calleeCode []⟩ := by
    simp [closAlloc, Heap.alloc, Heap.get]
  have hclos_val : closAlloc.2 = .obj s.heap.nextId := rfl
  have hfr6_adv : { fr6 with pc := some (code, 7) } =
      (({ fr with pc := some (code, 7) } : Frame).setLocal
        cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v) := by
    cases fr; rfl

  let calleeFr : Frame :=
    { block := default
      atIdx := 0
      locals := [(0, closAlloc.2), (1, litVal cand.v)]
      vars := []
      iters := []
      dest := .bind cand.dst
      evidence := s.currentEvidence
      pc := some (cand.calleeCode, 0) }
  let sCall : State :=
    { s with heap := closAlloc.1, frames := calleeFr :: { fr with pc := some (code, 7) } :: rest }
  have hshell_bc : bp.shell.bytecode = true := rfl
  have hs7_call : stepByteNoFuel bp s6 = .pure .op_apply sCall := by
    simp only [stepByteNoFuel, stepNoFuel, s6, hm, stepCode, hfr6_pc, hins6, hfr6_adv,
               stepInstr, stepOp, takeLocals, takeLocal_setLocal_ne _ _ _ _ hne_x_f,
               takeLocal_setLocal_self, Option.map_some, applyClosureVal, hclos_val,
               hclos_get, pushCallFrame, hshell_callee, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Program.enterFrame,
               hshell_bc, List.zip, List.zipWith, sCall, calleeFr]

  by_cases hev : s.currentEvidence = fr.evidence
  · -- Guard HIT: `s.currentEvidence = fr.evidence`
    have hev_dec : decide (s.currentEvidence = fr.evidence) = true := decide_eq_true hev
    have hnt_call : ¬ sCall.isTerminal := by rintro ⟨_, hout⟩; simp [sCall, hm] at hout
    have hcal0 : bp.instrAt cand.calleeCode 0 = some (.drop 0) := by
      simp [BProgram.instrAt, hcallee]
    have hcal1 : bp.instrAt cand.calleeCode 1 = some (.ret 1) := by
      simp [BProgram.instrAt, hcallee]
    let hAfterDrop := closAlloc.1.dropVal dropFuelConst closAlloc.2
    let calleeFr1 : Frame := { calleeFr with locals := [(1, litVal cand.v)], pc := some (cand.calleeCode, 1) }
    let sCal1 : State :=
      { s with heap := hAfterDrop, frames := calleeFr1 :: { fr with pc := some (code, 7) } :: rest }
    have hs8_drop : stepByteNoFuel bp sCall = .pure .instr_drop sCal1 := by
      simp only [stepByteNoFuel, stepNoFuel, sCall, hm, stepCode, hcal0,
                 stepInstr, calleeFr, Frame.takeLocal, List.find?, beq_self_eq_true,
                 Frame.takeLocal.removeFirst, ↓reduceIte, sCal1, calleeFr1, hAfterDrop]
    have hnt_cal1 : ¬ sCal1.isTerminal := by rintro ⟨_, hout⟩; simp [sCal1, hm] at hout
    let frEnd := ({ fr with pc := some (code, 7) } : Frame).setLocal cand.dst (litVal cand.v)
    let sEnd : State := { s with heap := hAfterDrop, frames := frEnd :: rest }
    have hs9_ret : stepByteNoFuel bp sCal1 = .pure .exit_return sEnd := by
      have hfilt_v : List.filter (fun v : VarSlot => !([] : List VarId).contains v.id) s.vars = s.vars := by
        simp
      have hfilt_i : List.filter (fun i : IterSlot => !([] : List IterId).contains i.id) s.iters = s.iters := by
        simp
      simp only [stepByteNoFuel, stepNoFuel, sCal1, hm, stepCode, hcal1,
                 stepInstr, calleeFr1, calleeFr, Frame.takeLocal, List.find?, beq_self_eq_true,
                 Frame.takeLocal.removeFirst, returnFrom, isReuseTokenVal_litVal,
                 Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
                 releaseFrameResources, List.map_nil, Heap.dropVals, List.foldl_nil,
                 List.filterMap_nil, List.flatMap_nil, hfilt_v, hfilt_i, List.head?_cons,
                 Option.bind_some, ← hev, stepReturn, deliverToFrame, sEnd, frEnd]

    -- Continue `bp'` through `.guardInlined`, `.drop`, `.move`, `.jump 7`
    let fr3o := (({ fr with pc := some (code, 3) } : Frame).setLocal
      cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v)
    let s3o : State := { s with heap := closAlloc.1, frames := fr3o :: rest }
    have hs'3 : stepByteNoFuel bp' s2o = .pure .op_apply s3o := by
      have hf3_ev : (({ fr with pc := some (code, 3) } : Frame).setLocal
          cand.fSlot closAlloc.2 |>.setLocal cand.xSlot (litVal cand.v)).evidence = fr.evidence := by
        cases fr; rfl
      unfold stepByteNoFuel stepNoFuel
      simp only [s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv]
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [hf3_ev, hev_dec]
      simp only [getLocal_setLocal_ne _ _ _ _ hne_x_f, getLocal_setLocal_self,
                 hclos_val, hclos_get, hfn'_tgt, beq_self_eq_true, Bool.and_self,
                 ↓reduceIte, s3o, fr3o, hm]
    have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o, hm] at hout
    have hfr3o_pc : fr3o.pc = some (code, 3) := rfl
    have hfr3o_adv : { fr3o with pc := some (code, 4) } =
        (({ fr with pc := some (code, 4) } : Frame).setLocal
          cand.fSlot closAlloc.2).setLocal cand.xSlot (litVal cand.v) := by
      cases fr; rfl

    let fr4o := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.xSlot (litVal cand.v)
    let s4o : State := { s with heap := hAfterDrop, frames := fr4o :: rest }
    have hs'4 : stepByteNoFuel bp' s3o = .pure .instr_drop s4o := by
      simp only [stepByteNoFuel, stepNoFuel, s3o, hm, stepCode, hfr3o_pc, hins'3, hfr3o_adv,
                 stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_x_f,
                 takeLocal_setLocal_self, Option.map_some, s4o, fr4o, hAfterDrop]
    have hnt4o : ¬ s4o.isTerminal := by rintro ⟨_, hout⟩; simp [s4o, hm] at hout
    have hfr4o_pc : fr4o.pc = some (code, 4) := rfl
    have hfr4o_adv : { fr4o with pc := some (code, 5) } =
        ({ fr with pc := some (code, 5) } : Frame).setLocal cand.xSlot (litVal cand.v) := by
      cases fr; rfl

    let fr5o := ({ fr with pc := some (code, 5) } : Frame).setLocal cand.dst (litVal cand.v)
    let s5o : State := { s with heap := hAfterDrop, frames := fr5o :: rest }
    have hs'5 : stepByteNoFuel bp' s4o = .pure .instr_dup s5o := by
      simp only [stepByteNoFuel, stepNoFuel, s4o, hm, stepCode, hfr4o_pc, hins'4, hfr4o_adv,
                 stepInstr, stepFused, stepOpt, takeLocal_setLocal_self,
                 isReuseTokenVal_litVal, Bool.false_eq_true, ↓reduceIte,
                 storeTop, s5o, fr5o]
    have hnt5o : ¬ s5o.isTerminal := by rintro ⟨_, hout⟩; simp [s5o, hm] at hout
    have hfr5o_pc : fr5o.pc = some (code, 5) := rfl
    have hfr5o_adv : { fr5o with pc := some (code, 6) } =
        ({ fr with pc := some (code, 6) } : Frame).setLocal cand.dst (litVal cand.v) := by
      cases fr; rfl
    have hjump5o : jump { fr5o with pc := some (code, 6) } 7 = frEnd := by
      rw [hfr5o_adv]; cases fr; rfl

    have hs'6 : stepByteNoFuel bp' s5o = .pure .exit_branch_true sEnd := by
      simp only [stepByteNoFuel, stepNoFuel, s5o, hm, stepCode, hfr5o_pc, hins'5,
                 stepInstr, stepFused, stepOpt, hjump5o, sEnd]

    have hsafeEnd : StateSafe (IsShortApplyMidPc bp) sEnd := by
      refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
      intro g hg
      simp only [sEnd, List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro c₂ pc₂ hpc₂ ⟨hpc_mid, _⟩
        simp [frEnd, Frame.setLocal] at hpc₂
        omega
      · exact hrest_s g hg
    exact .pure
      (.succ hnt hs1 (.succ hnt1 hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
        (.succ hnt4b hs5b (.succ hnt5b hs6 (.succ hnt6 hs7_call
          (.succ hnt_call hs8_drop (.succ hnt_cal1 hs9_ret (.zero sEnd))))))))))
      (.succ hnt hs'1 (.succ hnt1 hs'2 (.succ hnt2o hs'3 (.succ hnt3o hs'4
        (.succ hnt4o hs'5 (.succ hnt5o hs'6 (.zero sEnd)))))))
      ⟨rfl, hsafeEnd⟩
  · -- Guard MISS (`s.currentEvidence ≠ fr.evidence`): jumps to `pc = 6` (`s6`) and runs `.apply`
    have hev_dec : decide (s.currentEvidence = fr.evidence) = false := decide_eq_false hev
    have hjump_miss : jump (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.fSlot closAlloc.2 |>.setLocal cand.xSlot (litVal cand.v)) 6 = fr6 := by
      cases fr; rfl
    have hs'3_miss : stepByteNoFuel bp' s2o = .pure .op_apply s6 := by
      have hf3_ev : (({ fr with pc := some (code, 3) } : Frame).setLocal
          cand.fSlot closAlloc.2 |>.setLocal cand.xSlot (litVal cand.v)).evidence = fr.evidence := by
        cases fr; rfl
      unfold stepByteNoFuel stepNoFuel
      simp only [s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv]
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [hf3_ev, hev_dec]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hjump_miss, s6, hm]
    have hs'4_call : stepByteNoFuel bp' s6 = .pure .op_apply sCall := by
      simp only [stepByteNoFuel, stepNoFuel, s6, hm, stepCode, hfr6_pc, hins'6, hfr6_adv,
                 stepInstr, hshell_eq, stepOp, takeLocals, takeLocal_setLocal_ne _ _ _ _ hne_x_f,
                 takeLocal_setLocal_self, Option.map_some, applyClosureVal, hclos_val,
                 hclos_get, pushCallFrame, hshell_callee, List.length_cons, List.length_nil,
                 bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Program.enterFrame,
                 hshell_bc, List.zip, List.zipWith, sCall, calleeFr]
    have hsafeCall : StateSafe (IsShortApplyMidPc bp) sCall := by
      refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
      intro g hg
      simp only [sCall, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · intro c₂ pc₂ hpc₂
        simp [calleeFr] at hpc₂
        rcases hpc₂ with ⟨rfl, rfl⟩
        exact not_shortApplyMid_zero bp _
      · intro c₂ pc₂ hpc₂ ⟨hpc_mid, _⟩
        simp at hpc₂
        omega
      · exact hrest_s g hg
    exact .pure
      (.succ hnt hs1 (.succ hnt1 hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
        (.succ hnt4b hs5b (.succ hnt5b hs6 (.succ hnt6 hs7_call (.zero sCall))))))))
      (.succ hnt hs'1 (.succ hnt1 hs'2 (.succ hnt2o hs'3_miss
        (.succ hnt6 hs'4_call (.zero sCall)))))
      ⟨rfl, hsafeCall⟩

end Flick.Bytecode
