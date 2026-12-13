import Formal.Bytecode.Opt.ScalarizeCall.Preservation

/-!
# Entry Macro-Step Lemma for Scalarized Aggregate Call & Return (`pc = 0 -> 6`) (`#1819`)

Proves that at `pc = 0` of a function matching `scalarizeCandidate bp bf`,
10 pure steps in `bp` (`literal -> literal -> construct .aggregate -> call callee ->
callee.project -> callee.projectOwned -> callee.construct .aggregate -> callee.ret ->
caller.project -> caller.projectOwned`) match 4 pure steps in
`optimizeScalarizeCalls bp` (`literal -> literal ->
callDirect [d0, d1] scalCode [a0, a1] [] 6 -> scalCode.returnMulti [0, 1]`),
reaching the exact same state `sFinal` at `pc = 6` with `StateSafe (BadScalarize bp) sFinal`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem isReuseTokenVal_agg (h : Heap) (tag ord : Nat) (fs : List Val) :
    isReuseTokenVal h (.agg tag ord fs) = false := rfl

theorem dropVal_agg_two_lit (h : Heap) (tag ord : Nat) (v0 v1 : LitVal) :
    h.dropVal dropFuelConst (.agg tag ord [litVal v0, litVal v1]) = h := by
  unfold dropFuelConst
  simp only [Heap.dropVal]
  cases v0 <;> cases v1 <;> rfl

theorem releaseFrameResources_empty (s : State) (b : Block) (a : Nat) (d : Dest)
    (ev : Option OwnerId) (pc : Option (CodeId × Nat)) :
    releaseFrameResources s ⟨b, a, [], [], [], d, ev, pc⟩ = s := by
  cases s
  simp [releaseFrameResources, Heap.dropVals]

set_option maxHeartbeats 800000 in
theorem scalarizeCall_entry_macro {bp : BProgram}
    (hcan : canScalarizeCalls bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : ScalarizeCand}
    (hs : StateSafe (BadScalarize bp) s)
    (hrest_s : FramesSafe (BadScalarize bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : scalarizeCandidate bp bf = some cand) :
    MacroCase bp (optimizeScalarizeCalls bp)
      (fun x y => x = y ∧ StateSafe (BadScalarize bp) x) s s := by
  let bp' := optimizeScalarizeCalls bp
  let scalCode := freshDirectCodeId bp
  have hsh : bp'.shell = bp.shell := optimizeScalarizeCalls_shell bp
  have hfn' : bp'.getFunction code = some (optimizeScalarizeFn bp scalCode bf) := by
    rw [getFunction_optimizeScalarizeCalls hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne01, hne_d0, ⟨calleeFn, hcallee, hcallee_p, hcallee_c⟩, _⟩ :=
    scalarizeCandidate_spec hcand

  have hsh_callee : bp.shell.getFunction cand.calleeCode =
      some { params := [0], body := default } := by
    rw [shell_getFunction_eq, hcallee]; simp [hcallee_p]
  have hbc : bp.shell.bytecode = true := rfl
  have hscal_fn_none : bp'.getFunction scalCode = none := by
    rw [getFunction_optimizeScalarizeCalls hcan scalCode, getFunction_freshDirectCodeId_none bp]; rfl
  have hscal_dir : bp'.getDirectFunction scalCode = some scalarizeRetFn :=
    getDirectFunction_optimizeScalarizeCalls_eq hcan
  have hscal_ins0 : bp'.instrAt scalCode 0 = none := by
    simp [BProgram.instrAt, hscal_fn_none]
  have hscal_dir0 : bp'.directInstrAt scalCode 0 = some (.returnMulti [0, 1]) := by
    simp [BProgram.directInstrAt, hscal_dir, scalarizeRetFn]

  have hins0 : bp.instrAt code 0 = some (.literal cand.a0 cand.v0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins1 : bp.instrAt code 1 = some (.literal cand.a1 cand.v1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins2 : bp.instrAt code 2 =
      some (.construct cand.aggIn cand.tagIn [cand.a0, cand.a1] [] .aggregate none) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins3 : bp.instrAt code 3 = some (.call cand.aggOut cand.calleeCode [cand.aggIn]) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.project cand.d0 cand.aggOut 0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins5 : bp.instrAt code 5 = some (.projectOwned cand.d1 cand.aggOut 1) := by
    simp [BProgram.instrAt, hfn, hbf_code]

  have hc0 : bp.instrAt cand.calleeCode 0 = some (.project 1 0 0) := by
    simp [BProgram.instrAt, hcallee, hcallee_c]
  have hc1 : bp.instrAt cand.calleeCode 1 = some (.projectOwned 2 0 1) := by
    simp [BProgram.instrAt, hcallee, hcallee_c]
  have hc2 : bp.instrAt cand.calleeCode 2 =
      some (.construct 3 cand.tagOut [1, 2] [] .aggregate none) := by
    simp [BProgram.instrAt, hcallee, hcallee_c]
  have hc3 : bp.instrAt cand.calleeCode 3 = some (.ret 3) := by
    simp [BProgram.instrAt, hcallee, hcallee_c]

  have hins'0 : bp'.instrAt code 0 = some (.literal cand.a0 cand.v0) := by
    simp [BProgram.instrAt, hfn', optimizeScalarizeFn, hcand]
  have hins'1 : bp'.instrAt code 1 = some (.literal cand.a1 cand.v1) := by
    simp [BProgram.instrAt, hfn', optimizeScalarizeFn, hcand]
  have hins'2 : bp'.instrAt code 2 =
      some (.callDirect [cand.d0, cand.d1] scalCode [cand.a0, cand.a1] [] 6) := by
    simp [BProgram.instrAt, hfn', optimizeScalarizeFn, hcand]

  -- Shared steps 0 -> 1 -> 2 in both `bp` and `bp'`: stage `a0 := v0`, `a1 := v1`.
  let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.a0 (litVal cand.v0)
  let s1 : State := { s with frames := fr1 :: rest }
  have hs1 : stepByteNoFuel bp s = .pure .op_literal s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins0, stepInstr, stepOp, storeTop, s1, fr1]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1 := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, storeTop, s1, fr1]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
  have hfr1_pc : fr1.pc = some (code, 1) := rfl
  have hfr1_adv : { fr1 with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.a0 (litVal cand.v0) := by
    cases fr; rfl

  let fr2 := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.a0 (litVal cand.v0)).setLocal cand.a1 (litVal cand.v1)
  let s2 : State := { s with frames := fr2 :: rest }
  have hs2 : stepByteNoFuel bp s1 = .pure .op_literal s2 := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
               stepInstr, stepOp, storeTop, s2, fr2]
    cases cand.v1 <;> rfl
  have hs'2 : stepByteNoFuel bp' s1 = .pure .op_literal s2 := by
    simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins'1, hfr1_adv,
               stepInstr, stepOp, storeTop, s2, fr2]
    cases cand.v1 <;> rfl
  have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
  have hfr2_pc : fr2.pc = some (code, 2) := rfl
  have hfr2_adv : { fr2 with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.a0 (litVal cand.v0)).setLocal cand.a1 (litVal cand.v1) := by
    cases fr; rfl

  have htake_args : takeLocals { fr2 with pc := some (code, 3) } [cand.a0, cand.a1] =
      some ([litVal cand.v0, litVal cand.v1], { fr with pc := some (code, 3) }) := by
    rw [hfr2_adv]
    simp only [takeLocals, takeLocal_setLocal_ne _ _ _ _ hne01,
               takeLocal_setLocal_self, Option.map_some]

  -- Base steps 3..10 in `bp`.
  let aggInVal : Val := .agg cand.tagIn 2 [litVal cand.v0, litVal cand.v1]
  let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal cand.aggIn aggInVal
  let s3b : State := { s with frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2 = .pure .op_construct_with_dicts s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2,
               stepInstr, stepOp, stepConstruct, List.append_nil, htake_args,
               List.length_cons, List.length_nil, storeTop, s3b, fr3b, aggInVal]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ({ fr with pc := some (code, 4) } : Frame).setLocal cand.aggIn aggInVal := by
    cases fr; rfl

  let frC0 : Frame :=
    { block := default, atIdx := 0, locals := [(0, aggInVal)],
      vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
      pc := some (cand.calleeCode, 0) }
  let s4b : State := { s with mode := .running, frames := frC0 :: { fr with pc := some (code, 4) } :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .op_call s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, stepOp, takeLocals, takeLocal_setLocal_self,
               pushCallFrame, hsh_callee, Program.enterFrame, hbc, List.length_cons,
               List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               List.zip_cons_cons, List.zip_nil_right, s4b, frC0]
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b] at hout

  let frC1 : Frame :=
    { block := default, atIdx := 0, locals := [(1, litVal cand.v0), (0, aggInVal)],
      vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
      pc := some (cand.calleeCode, 1) }
  let s5b : State := { s with mode := .running, frames := frC1 :: { fr with pc := some (code, 4) } :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .op_project s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, stepCode, frC0, hc0, stepInstr, stepOp,
               stepProject, Frame.getLocal, List.find?, beq_self_eq_true, Option.map_some,
               aggInVal, List.getElem?_cons_zero, dupVal_litVal, storeTop, Frame.setLocal,
               s5b, frC1]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b] at hout

  let frC2 : Frame :=
    { block := default, atIdx := 0, locals := [(2, litVal cand.v1), (1, litVal cand.v0)],
      vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
      pc := some (cand.calleeCode, 2) }
  let s6b : State := { s with mode := .running, frames := frC2 :: { fr with pc := some (code, 4) } :: rest }
  have hfrC1_pc : frC1.pc = some (cand.calleeCode, 1) := rfl
  have htake_c1 :
      ({ frC1 with pc := some (cand.calleeCode, 2) } : Frame).takeLocal 0 =
        some (aggInVal,
          { block := default, atIdx := 0, locals := [(1, litVal cand.v0)],
            vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
            pc := some (cand.calleeCode, 2) }) := by
    simp [frC1, Frame.takeLocal, Frame.takeLocal.removeFirst]
  have hs6b : stepByteNoFuel bp s5b = .pure .op_project s6b := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, stepCode, hfrC1_pc, hc1, stepInstr, stepFused,
               htake_c1, aggInVal, projectField, List.getElem?_cons_succ, List.getElem?_cons_zero,
               dupVal_litVal, dropVal_agg_two_lit, storeTop, Frame.setLocal, s6b, frC2]
  have hnt6b : ¬ s6b.isTerminal := by rintro ⟨_, hout⟩; simp [s6b] at hout

  let aggOutVal : Val := .agg cand.tagOut 2 [litVal cand.v0, litVal cand.v1]
  let frC3 : Frame :=
    { block := default, atIdx := 0, locals := [(3, aggOutVal)],
      vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
      pc := some (cand.calleeCode, 3) }
  let s7b : State := { s with mode := .running, frames := frC3 :: { fr with pc := some (code, 4) } :: rest }
  have hfrC2_pc : frC2.pc = some (cand.calleeCode, 2) := rfl
  have htake_c2 :
      takeLocals { frC2 with pc := some (cand.calleeCode, 3) } [1, 2] =
        some ([litVal cand.v0, litVal cand.v1],
          { block := default, atIdx := 0, locals := [],
            vars := [], iters := [], dest := .bind cand.aggOut, evidence := s.currentEvidence,
            pc := some (cand.calleeCode, 3) }) := by
    simp [frC2, takeLocals, Frame.takeLocal, Frame.takeLocal.removeFirst]
  have hs7b : stepByteNoFuel bp s6b = .pure .op_construct_with_dicts s7b := by
    simp only [stepByteNoFuel, stepNoFuel, s6b, stepCode, hfrC2_pc, hc2, stepInstr, stepOp,
               stepConstruct, List.append_nil, htake_c2,
               List.length_cons, List.length_nil, storeTop, Frame.setLocal,
               s7b, frC3, aggOutVal]
  have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout

  let fr4b := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.aggOut aggOutVal
  let s8b : State :=
    { s with mode := .running, currentEvidence := fr.evidence, frames := fr4b :: rest }
  have hs8b : stepByteNoFuel bp s7b = .pure .exit_return s8b := by
    simp only [stepByteNoFuel, stepNoFuel, s7b, stepCode, frC3, hc3, stepInstr,
               Frame.takeLocal, Frame.takeLocal.removeFirst, List.find?, beq_self_eq_true,
               returnFrom, aggOutVal, isReuseTokenVal_agg, Bool.false_eq_true, ↓reduceIte,
               List.isEmpty_nil, Bool.not_true, releaseFrameResources_empty,
               List.head?_cons, Option.bind_some, stepReturn, deliverToFrame, s8b, fr4b]
  have hnt8b : ¬ s8b.isTerminal := by rintro ⟨_, hout⟩; simp [s8b] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      ({ fr with pc := some (code, 5) } : Frame).setLocal cand.aggOut aggOutVal := by
    cases fr; rfl

  let fr5b := (({ fr with pc := some (code, 5) } : Frame).setLocal
    cand.aggOut aggOutVal).setLocal cand.d0 (litVal cand.v0)
  let s9b : State :=
    { s with mode := .running, currentEvidence := fr.evidence, frames := fr5b :: rest }
  have hs9b : stepByteNoFuel bp s8b = .pure .op_project s9b := by
    simp only [stepByteNoFuel, stepNoFuel, s8b, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, stepOp, stepProject, getLocal_setLocal_self, aggOutVal,
               List.getElem?_cons_zero, dupVal_litVal, storeTop, s9b, fr5b]
  have hnt9b : ¬ s9b.isTerminal := by rintro ⟨_, hout⟩; simp [s9b] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      (({ fr with pc := some (code, 6) } : Frame).setLocal
        cand.aggOut aggOutVal).setLocal cand.d0 (litVal cand.v0) := by
    cases fr; rfl

  let frFinal := (({ fr with pc := some (code, 6) } : Frame).setLocal
    cand.d0 (litVal cand.v0)).setLocal cand.d1 (litVal cand.v1)
  let sFinal : State :=
    { s with mode := .running, currentEvidence := fr.evidence, frames := frFinal :: rest }
  have hs10b : stepByteNoFuel bp s9b = .pure .op_project sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s9b, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, stepFused, takeLocal_setLocal_ne _ _ _ _ hne_d0,
               takeLocal_setLocal_self, Option.map_some, aggOutVal, projectField,
               List.getElem?_cons_succ, List.getElem?_cons_zero, dupVal_litVal,
               dropVal_agg_two_lit, storeTop, sFinal, frFinal]

  -- Optimized steps 3..4 in `bp'`: `.callDirect [d0, d1] scalCode [a0, a1] [] 6` -> `.returnMulti [0, 1]`.
  have hjmp_fr : jump { fr with pc := some (code, 3) } 6 = { fr with pc := some (code, 6) } := by
    cases fr; rfl
  let frScal : Frame :=
    { block := default, atIdx := 0,
      locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
      vars := [], iters := [], dest := .bindMulti [cand.d0, cand.d1],
      evidence := s.currentEvidence, pc := some (scalCode, 0) }
  let s3o : State := { s with mode := .running, frames := frScal :: { fr with pc := some (code, 6) } :: rest }
  have hs'3 : stepByteNoFuel bp' s2 = .pure .op_call s3o := by
    simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins'2,
               stepInstr, stepFused, stepOpt, directCallFast, hscal_fn_none, hscal_dir,
               Option.orElse_none, Option.isSome_some, poolGuardsOk, List.all_nil,
               Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               htake_args, List.all_cons, isReuseTokenVal_litVal, Bool.not_false,
               Bool.false_and, pushDirectFrame, directEnterFrame, scalarizeRetFn,
               List.length_cons, List.length_nil, bne_self_eq_false,
               List.range, List.range.loop, List.zip_cons_cons, List.zip_nil_right,
               Option.map_some, hjmp_fr, s3o, frScal]
  have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o] at hout

  have hs'4 : stepByteNoFuel bp' s3o = .pure .exit_return sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s3o, stepCode, frScal, hscal_ins0, hscal_dir0,
               stepInstr, stepFused, stepOpt, takeLocals, Frame.takeLocal,
               Frame.takeLocal.removeFirst, List.find?, beq_self_eq_true,
               returnMultiFrom, List.all_cons, List.all_nil, isReuseTokenVal_litVal,
               Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               List.isEmpty_nil, releaseFrameResources_empty,
               List.head?_cons, Option.bind_some, deliverMultiToFrame,
               List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
               List.foldl_cons, List.foldl_nil, sFinal, frFinal]

  have hsafe_final : StateSafe (BadScalarize bp) sFinal := by
    refine ⟨?_, trivial, hs.conts, hs.fibers⟩
    intro g hg; simp only [sFinal, List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc6
      simp only [frFinal, Frame.setLocal, Option.some.injEq, Prod.mk.injEq] at hpc6
      obtain ⟨rfl, rfl⟩ := hpc6
      rintro (⟨h15, _⟩ | hnone)
      · omega
      · simp [hfn] at hnone
    · exact hrest_s g hg

  exact .pure
    (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3b (.succ hnt3b hs4b (.succ hnt4b hs5b
      (.succ hnt5b hs6b (.succ hnt6b hs7b (.succ hnt7b hs8b (.succ hnt8b hs9b
        (.succ hnt9b hs10b (.zero sFinal)))))))))))
    (.succ hnt hs'1 (.succ hnt1 hs'2 (.succ hnt2 hs'3 (.succ hnt3o hs'4 (.zero sFinal)))))
    ⟨rfl, hsafe_final⟩

end Flick.Bytecode
