import Formal.Bytecode.Opt.TaggedSumReturn.MacroTrue

/-!
# False-Payload Arm Macro-Step Lemma for 2-Tag Sum Returns (`#2117`)

Proves `taggedSumReturn_entry_macro_false` for the 1-field false arm (`Result`
`Err vf`, where `cand.dst = some d`, `cand.sel = false`, `cand.vF = some vf`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 800000 in
theorem taggedSumReturn_entry_macro_false {bp : BProgram}
    {vT : LitVal} {vF : Option LitVal}
    (hcan : canTaggedSumReturn bp = true)
    (hpay : firstTaggedSumPayloads bp = some (vT, vF))
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : TaggedSumCand} {d : Nat}
    (hs : StateSafe (BadTaggedSum bp vT vF) s)
    (hrest_s : FramesSafe (BadTaggedSum bp vT vF) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hmatch : taggedSumMatch bp vT vF bf = some cand)
    (hdst : cand.dst = some d)
    (hsel : cand.sel = false) :
    MacroCase bp (optimizeTaggedSumReturn bp)
      (fun x y => x = y ∧ StateSafe (BadTaggedSum bp vT vF) x) s s := by
  let bp' := optimizeTaggedSumReturn bp
  let sretCode := freshSumCodeId bp
  have hfn' : bp'.getFunction code = some (optimizeTaggedSumFn bp sretCode vT vF bf) := by
    rw [getFunction_optimizeTaggedSumReturn hcan hpay code, hfn]; rfl
  obtain ⟨hcand, hvT, hvF⟩ := taggedSumMatch_spec hmatch
  subst hvT; subst hvF
  obtain ⟨⟨calleeFn, hcallee, hex⟩, _, _, _, hspec⟩ := taggedSumCandidate_spec hcand
  obtain ⟨hcallee_p, hcallee_some, _⟩ := extractTaggedSumCallee_cases hex
  rw [hdst] at hspec; dsimp only at hspec
  obtain ⟨hbf_code, hne_rd, hsel_or_vf⟩ := hspec
  rw [hsel] at hsel_or_vf
  cases hv : cand.vF with
  | none => simp [hv] at hsel_or_vf
  | some vf =>
      have hcallee_c := hcallee_some vf hv
      have hsh_callee : bp.shell.getFunction cand.calleeCode =
          some { params := [0], body := default } := by
        rw [shell_getFunction_eq, hcallee]; simp [hcallee_p]
      have hbc : bp.shell.bytecode = true := rfl
      have hsret_fn_none : bp'.getFunction sretCode = none := by
        rw [getFunction_optimizeTaggedSumReturn hcan hpay sretCode,
            getFunction_freshSumCodeId_none bp]
        rfl
      have hsret_dir : bp'.getDirectFunction sretCode = some (taggedSumRetFn cand.vT cand.vF) :=
        getDirectFunction_optimizeTaggedSumReturn_eq hcan hpay
      have hsret_ins : ∀ k, bp'.instrAt sretCode k = none := fun k => by
        simp [BProgram.instrAt, hsret_fn_none]
      have hsret_dir0 : bp'.directInstrAt sretCode 0 = some (.branch 0 1 4) := by
        simp [BProgram.directInstrAt, hsret_dir, taggedSumRetFn]
      have hsret_dir4 : bp'.directInstrAt sretCode 4 = some (.literal 1 (.bool false)) := by
        simp [BProgram.directInstrAt, hsret_dir, taggedSumRetFn]
      have hsret_dir5 : bp'.directInstrAt sretCode 5 = some (.literal 2 vf) := by
        simp [BProgram.directInstrAt, hsret_dir, taggedSumRetFn, hv]
      have hsret_dir6 : bp'.directInstrAt sretCode 6 = some (.returnMulti [1, 2]) := by
        simp [BProgram.directInstrAt, hsret_dir, taggedSumRetFn]

      have hins0 : bp.instrAt code 0 = some (.literal cand.arg (.bool false)) := by
        simp [BProgram.instrAt, hfn, hbf_code, hsel]
      have hins1 : bp.instrAt code 1 = some (.call cand.ret cand.calleeCode [cand.arg]) := by
        simp [BProgram.instrAt, hfn, hbf_code]
      have hins2 : bp.instrAt code 2 = some (.projectOwned d cand.ret 0) := by
        simp [BProgram.instrAt, hfn, hbf_code]
      have hins3 : bp.instrAt code 3 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn, hbf_code]
      have hins'0 : bp'.instrAt code 0 = some (.literal cand.arg (.bool false)) := by
        simp [BProgram.instrAt, hfn', optimizeTaggedSumFn, hmatch, hdst, hsel]
      have hins'1 : bp'.instrAt code 1 =
          some (.callDirect [cand.ret, d] sretCode [cand.arg] [] 2) := by
        simp [BProgram.instrAt, hfn', optimizeTaggedSumFn, hmatch, hdst]
      have hins'2 : bp'.instrAt code 2 = some (.branch cand.ret 4 3) := by
        simp [BProgram.instrAt, hfn', optimizeTaggedSumFn, hmatch, hdst]
      have hins'3 : bp'.instrAt code 3 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn', optimizeTaggedSumFn, hmatch, hdst]

      have hc0 : bp.instrAt cand.calleeCode 0 = some (.branch 0 1 4) := by
        simp [BProgram.instrAt, hcallee, hcallee_c]
      have hc4 : bp.instrAt cand.calleeCode 4 = some (.literal 1 vf) := by
        simp [BProgram.instrAt, hcallee, hcallee_c]
      have hc5 : bp.instrAt cand.calleeCode 5 =
          some (.construct 2 cand.tagF [1] [] .aggregate none) := by
        simp [BProgram.instrAt, hcallee, hcallee_c]
      have hc6 : bp.instrAt cand.calleeCode 6 = some (.ret 2) := by
        simp [BProgram.instrAt, hcallee, hcallee_c]

      let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.arg (.bool false)
      let s1 : State := { s with frames := fr1 :: rest }
      have hs1 : stepByteNoFuel bp s = .pure .op_literal s1 := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                   hins0, stepInstr, stepOp, storeTop, s1, fr1]
      have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1 := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                   hins'0, stepInstr, stepOp, storeTop, s1, fr1]
      have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
      have hfr1_pc : fr1.pc = some (code, 1) := rfl
      have hfr1_adv : { fr1 with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal cand.arg (.bool false) := by
        cases fr; rfl

      let frC0 : Frame :=
        { block := default, atIdx := 0, locals := [(0, .bool false)],
          vars := [], iters := [], dest := .bind cand.ret,
          evidence := s.currentEvidence, pc := some (cand.calleeCode, 0) }
      let s2b : State := { s with mode := .running, frames := frC0 :: { fr with pc := some (code, 2) } :: rest }
      have hs2b : stepByteNoFuel bp s1 = .pure .op_call s2b := by
        simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
                   stepInstr, stepOp, takeLocals, takeLocal_setLocal_self,
                   pushCallFrame, hsh_callee, Program.enterFrame, hbc, List.length_cons,
                   List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                   List.zip_cons_cons, List.zip_nil_right, s2b, frC0]
      have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b] at hout

      let frC4 : Frame := { frC0 with locals := [], pc := some (cand.calleeCode, 4) }
      let s3b : State := { s with mode := .running, frames := frC4 :: { fr with pc := some (code, 2) } :: rest }
      have hs3b : stepByteNoFuel bp s2b = .pure .exit_branch_false s3b := by
        simp [stepByteNoFuel, stepNoFuel, s2b, stepCode, frC0, hc0, stepInstr,
              Frame.takeLocal, Frame.takeLocal.removeFirst, branchOn, jump, s3b, frC4]
      have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b] at hout

      let frC5 : Frame := { frC0 with locals := [(1, litVal vf)], pc := some (cand.calleeCode, 5) }
      let s4b : State := { s with mode := .running, frames := frC5 :: { fr with pc := some (code, 2) } :: rest }
      have hs4b : stepByteNoFuel bp s3b = .pure .op_literal s4b := by
        simp only [stepByteNoFuel, stepNoFuel, s3b, stepCode, frC4, hc4, stepInstr,
                   stepOp, storeTop, Frame.setLocal, s4b, frC5, frC0]
        cases vf <;> rfl
      have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b] at hout

      let aggF : Val := .agg cand.tagF 1 [litVal vf]
      let frC6 : Frame := { frC0 with locals := [(2, aggF)], pc := some (cand.calleeCode, 6) }
      let s5b : State := { s with mode := .running, frames := frC6 :: { fr with pc := some (code, 2) } :: rest }
      have hs5b : stepByteNoFuel bp s4b = .pure .op_construct_with_dicts s5b := by
        simp [stepByteNoFuel, stepNoFuel, s4b, stepCode, frC5, hc5, stepInstr, stepOp,
              stepConstruct, takeLocals, Frame.takeLocal, Frame.takeLocal.removeFirst,
              storeTop, Frame.setLocal, s5b, frC6, frC0, aggF]
      have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b] at hout

      let fr2b := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.ret aggF
      let s6b : State := { s with mode := .running, currentEvidence := fr.evidence, frames := fr2b :: rest }
      have hs6b : stepByteNoFuel bp s5b = .pure .exit_return s6b := by
        simp [stepByteNoFuel, stepNoFuel, s5b, stepCode, frC6, hc6, stepInstr,
              Frame.takeLocal, Frame.takeLocal.removeFirst, returnFrom, aggF,
              isReuseTokenVal_agg, releaseFrameResources_empty, stepReturn, deliverToFrame,
              s6b, fr2b, frC0]
      have hnt6b : ¬ s6b.isTerminal := by rintro ⟨_, hout⟩; simp [s6b] at hout
      have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
      have hfr2b_adv : { fr2b with pc := some (code, 3) } =
          ({ fr with pc := some (code, 3) } : Frame).setLocal cand.ret aggF := by cases fr; rfl

      let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal d (litVal vf)
      let s7b : State := { s with mode := .running, currentEvidence := fr.evidence, frames := fr3b :: rest }
      have hs7b : stepByteNoFuel bp s6b = .pure .op_project s7b := by
        simp only [stepByteNoFuel, stepNoFuel, s6b, stepCode, hfr2b_pc, hins2, hfr2b_adv,
                   stepInstr, stepFused, takeLocal_setLocal_self, aggF, projectField,
                   List.getElem?_cons_zero, dupVal_litVal, dropVal_agg_one_lit, storeTop, s7b, fr3b]
      have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout
      have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
      have hjmp_fr3b : jump { fr3b with pc := some (code, 4) } 4 =
          ({ fr with pc := some (code, 4) } : Frame).setLocal d (litVal vf) := by cases fr; rfl

      let frFinal := ({ fr with pc := some (code, 4) } : Frame).setLocal d (litVal vf)
      let sFinal : State := { s with mode := .running, currentEvidence := fr.evidence, frames := frFinal :: rest }
      have hs8b : stepByteNoFuel bp s7b = .pure .exit_branch_true sFinal := by
        simp [stepByteNoFuel, stepNoFuel, s7b, stepCode, hfr3b_pc, hins3, stepInstr,
              stepFused, stepOpt, hjmp_fr3b, sFinal, frFinal]

      have hjmp_fr2 : jump { fr with pc := some (code, 2) } 2 = { fr with pc := some (code, 2) } := by
        cases fr; rfl
      let frS0 : Frame :=
        { block := default, atIdx := 0, locals := [(0, .bool false)],
          vars := [], iters := [], dest := .bindMulti [cand.ret, d],
          evidence := s.currentEvidence, pc := some (sretCode, 0) }
      let s2o : State := { s with mode := .running, frames := frS0 :: { fr with pc := some (code, 2) } :: rest }
      have hs'2 : stepByteNoFuel bp' s1 = .pure .op_call s2o := by
        simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins'1, hfr1_adv,
                   stepInstr, stepFused, stepOpt, directCallFast, hsret_fn_none, hsret_dir,
                   Option.orElse_none, Option.isSome_some, poolGuardsOk, List.all_nil,
                   Bool.and_self, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
                   takeLocals, takeLocal_setLocal_self, Option.map_some, List.all_cons,
                   isReuseTokenVal, Bool.not_false, pushDirectFrame, directEnterFrame,
                   taggedSumRetFn, List.length_cons, List.length_nil, bne_self_eq_false,
                   List.range, List.range.loop, List.zip_cons_cons, List.zip_nil_right,
                   hjmp_fr2, s2o, frS0]
      have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o] at hout

      let frS4 : Frame := { frS0 with locals := [], pc := some (sretCode, 4) }
      let s3o : State := { s with mode := .running, frames := frS4 :: { fr with pc := some (code, 2) } :: rest }
      have hs'3 : stepByteNoFuel bp' s2o = .pure .exit_branch_false s3o := by
        simp [stepByteNoFuel, stepNoFuel, s2o, stepCode, frS0, hsret_ins, hsret_dir0,
              stepInstr, Frame.takeLocal, Frame.takeLocal.removeFirst, branchOn, jump, s3o, frS4]
      have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o] at hout

      let frS5 : Frame := { frS0 with locals := [(1, .bool false)], pc := some (sretCode, 5) }
      let s4o : State := { s with mode := .running, frames := frS5 :: { fr with pc := some (code, 2) } :: rest }
      have hs'4 : stepByteNoFuel bp' s3o = .pure .op_literal s4o := by
        simp [stepByteNoFuel, stepNoFuel, s3o, stepCode, frS4, hsret_ins, hsret_dir4,
              stepInstr, stepOp, storeTop, Frame.setLocal, s4o, frS5, frS0]
      have hnt4o : ¬ s4o.isTerminal := by rintro ⟨_, hout⟩; simp [s4o] at hout

      let frS6 : Frame := { frS0 with locals := [(2, litVal vf), (1, .bool false)], pc := some (sretCode, 6) }
      let s5o : State := { s with mode := .running, frames := frS6 :: { fr with pc := some (code, 2) } :: rest }
      have hs'5 : stepByteNoFuel bp' s4o = .pure .op_literal s5o := by
        simp only [stepByteNoFuel, stepNoFuel, s4o, stepCode, frS5, hsret_ins, hsret_dir5,
                   stepInstr, stepOp, storeTop, Frame.setLocal, s5o, frS6, frS0]
        cases vf <;> rfl
      have hnt5o : ¬ s5o.isTerminal := by rintro ⟨_, hout⟩; simp [s5o] at hout

      let fr2o := (({ fr with pc := some (code, 2) } : Frame).setLocal cand.ret (.bool false)).setLocal d (litVal vf)
      let s6o : State := { s with mode := .running, currentEvidence := fr.evidence, frames := fr2o :: rest }
      have hs'6 : stepByteNoFuel bp' s5o = .pure .exit_return s6o := by
        have hrt_b : isReuseTokenVal s.heap (.bool false) = false := rfl
        simp [stepByteNoFuel, stepNoFuel, s5o, stepCode, frS6, hsret_ins, hsret_dir6,
              stepInstr, stepFused, stepOpt, takeLocals, Frame.takeLocal,
              Frame.takeLocal.removeFirst, returnMultiFrom, hrt_b,
              isReuseTokenVal_litVal, releaseFrameResources_empty, deliverMultiToFrame,
              s6o, fr2o, frS0]
      have hnt6o : ¬ s6o.isTerminal := by rintro ⟨_, hout⟩; simp [s6o] at hout
      have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
      have hfr2o_adv : { fr2o with pc := some (code, 3) } =
          (({ fr with pc := some (code, 3) } : Frame).setLocal cand.ret (.bool false)).setLocal d (litVal vf) := by
        cases fr; rfl
      have hne_dr : d ≠ cand.ret := hne_rd.symm
      have hjmp_fr2o : jump (({ fr with pc := some (code, 3) } : Frame).setLocal d (litVal vf)) 3 = fr3b := by
        cases fr; rfl
      have hs'7 : stepByteNoFuel bp' s6o = .pure .exit_branch_false s7b := by
        simp only [stepByteNoFuel, stepNoFuel, s6o, stepCode, hfr2o_pc, hins'2, hfr2o_adv,
                   stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_dr,
                   takeLocal_setLocal_self, Option.map_some, branchOn, hjmp_fr2o, s7b]
      have hs'8 : stepByteNoFuel bp' s7b = .pure .exit_branch_true sFinal := by
        simp [stepByteNoFuel, stepNoFuel, s7b, stepCode, hfr3b_pc, hins'3, stepInstr,
              stepFused, stepOpt, hjmp_fr3b, sFinal, frFinal]

      have hsafe_final : StateSafe (BadTaggedSum bp cand.vT cand.vF) sFinal := by
        refine ⟨?_, trivial, hs.conts, hs.fibers⟩
        intro g hg; simp only [sFinal, List.mem_cons] at hg
        rcases hg with rfl | hg
        · intro c pc hp
          simp only [frFinal, Frame.setLocal, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          rintro (⟨h13, _⟩ | ⟨hnone, _⟩)
          · omega
          · simp [hfn] at hnone
        · exact hrest_s g hg

      exact .pure
        (.succ hnt hs1 (.succ hnt1 hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
          (.succ hnt4b hs5b (.succ hnt5b hs6b (.succ hnt6b hs7b
            (.succ hnt7b hs8b (.zero sFinal)))))))))
        (.succ hnt hs'1 (.succ hnt1 hs'2 (.succ hnt2o hs'3 (.succ hnt3o hs'4
          (.succ hnt4o hs'5 (.succ hnt5o hs'6 (.succ hnt6o hs'7
            (.succ hnt7b hs'8 (.zero sFinal)))))))))
        ⟨rfl, hv ▸ hsafe_final⟩

end Flick.Bytecode
