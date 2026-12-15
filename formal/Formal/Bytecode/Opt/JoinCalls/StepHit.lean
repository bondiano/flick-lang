import Formal.Bytecode.Opt.JoinCalls.Defs

/-!
# Guard-Hit Branch Chains for Intra-Frame Join-Call Splicing (`#1855`)

Proves the post-guard execution chains in `bp` (`s8b -> sFinal` in 3 steps) and
`optimizeJoinCalls bp` (`s2o -> sFinal` in 3 steps) for both `cand.b = true` and
`cand.b = false` when `s.currentEvidence = fr.evidence`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 800000 in
theorem joinCall_hit_true
    {bp : BProgram} {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {cand : JoinCallCand} {joinFn : BFunction}
    (hm : s.mode = .running)
    (hjoin : bp.getFunction cand.joinCode = some joinFn)
    (hjoin_c : joinFn.code =
      [.branch 0 1 3, .literal 1 cand.vt, .ret 1, .literal 2 cand.vf, .ret 2])
    (hins'2 : (optimizeJoinCalls bp).instrAt code 2 = some (.branch cand.c0 3 5))
    (hins'3 : (optimizeJoinCalls bp).instrAt code 3 = some (.literal cand.dst cand.vt))
    (hins'4 : (optimizeJoinCalls bp).instrAt code 4 = some (.jump 8))
    (hev : s.currentEvidence = fr.evidence)
    (hb : cand.b = true) :
    let bp' := optimizeJoinCalls bp
    let frJ0 : Frame :=
      { block := default, atIdx := 0, locals := [(0, .bool cand.b)],
        vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
        pc := some (cand.joinCode, 0) }
    let s8b : State :=
      { s with mode := .running, frames := frJ0 :: { fr with pc := some (code, 8) } :: rest }
    let fr2o : Frame :=
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.c0 (.bool cand.b)
    let s2o : State := { s with frames := fr2o :: rest }
    let resVal := litVal cand.vt
    let frFinal := ({ fr with pc := some (code, 8) } : Frame).setLocal cand.dst resVal
    let sFinal : State := { s with mode := .running, frames := frFinal :: rest }
    PureChain (stepByteNoFuel bp) 3 s8b sFinal ∧
    PureChain (stepByteNoFuel bp') 3 s2o sFinal := by
  intro bp' frJ0 s8b fr2o s2o resVal frFinal sFinal
  have hfilt_v : List.filter (fun v : VarSlot => !([] : List VarId).contains v.id) s.vars = s.vars := by
    simp
  have hfilt_i : List.filter (fun i : IterSlot => !([] : List IterId).contains i.id) s.iters = s.iters := by
    simp
  have hj0 : bp.instrAt cand.joinCode 0 = some (.branch 0 1 3) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]
  have hj1 : bp.instrAt cand.joinCode 1 = some (.literal 1 cand.vt) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]
  have hj2 : bp.instrAt cand.joinCode 2 = some (.ret 1) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]

  have hnt8b : ¬ s8b.isTerminal := by rintro ⟨_, hout⟩; simp [s8b] at hout
  let frJ1 : Frame :=
    { block := default, atIdx := 0, locals := [],
      vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
      pc := some (cand.joinCode, 1) }
  let s9b : State :=
    { s with mode := .running, frames := frJ1 :: { fr with pc := some (code, 8) } :: rest }
  have hs9b : stepByteNoFuel bp s8b = .pure .exit_branch_true s9b := by
    simp only [stepByteNoFuel, stepNoFuel, s8b, stepCode, frJ0, hj0, stepInstr,
               Frame.takeLocal, Frame.takeLocal.removeFirst, List.find?, beq_self_eq_true,
               Option.map_some, ↓reduceIte, hb, branchOn, jump, s9b, frJ1]
  have hnt9b : ¬ s9b.isTerminal := by rintro ⟨_, hout⟩; simp [s9b] at hout

  let frJ2 : Frame :=
    { block := default, atIdx := 0, locals := [(1, resVal)],
      vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
      pc := some (cand.joinCode, 2) }
  let s10b : State :=
    { s with mode := .running, frames := frJ2 :: { fr with pc := some (code, 8) } :: rest }
  have hs10b : stepByteNoFuel bp s9b = .pure .op_literal s10b := by
    simp only [stepByteNoFuel, stepNoFuel, s9b, stepCode, frJ1, hj1, stepInstr, stepOp,
               storeTop, Frame.setLocal, s10b, frJ2, resVal]
    cases cand.vt <;> rfl
  have hnt10b : ¬ s10b.isTerminal := by rintro ⟨_, hout⟩; simp [s10b] at hout

  have htake_j2 :
      ({ frJ2 with pc := some (cand.joinCode, 3) } : Frame).takeLocal 1 =
        some (resVal,
          { block := default, atIdx := 0, locals := [],
            vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
            pc := some (cand.joinCode, 3) }) := by
    simp [frJ2, Frame.takeLocal, Frame.takeLocal.removeFirst]
  have hs11b : stepByteNoFuel bp s10b = .pure .exit_return sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s10b, stepCode, frJ2, hj2, stepInstr,
               htake_j2, returnFrom, resVal, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
               releaseFrameResources, List.map_nil, Heap.dropVals, List.foldl_nil,
               List.filterMap_nil, hfilt_v, hfilt_i, List.head?_cons, Option.bind_some,
               ← hev, stepReturn, deliverToFrame, sFinal, frFinal]
    cases s; dsimp only at hm; subst hm; rfl

  have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o, hm] at hout
  have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
  have hfr2o_adv : { fr2o with pc := some (code, 3) } =
      ({ fr with pc := some (code, 3) } : Frame).setLocal cand.c0 (.bool cand.b) := by
    cases fr; rfl
  let s3o : State :=
    { s with mode := .running, frames := { fr with pc := some (code, 3) } :: rest }
  have hs'3 : stepByteNoFuel bp' s2o = .pure .exit_branch_true s3o := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv,
               stepInstr, takeLocal_setLocal_self, hb, branchOn, jump, s3o]
    cases fr; cases s; dsimp only at hm; subst hm; rfl
  have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o] at hout

  let fr4o := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.dst resVal
  let s4o : State := { s with mode := .running, frames := fr4o :: rest }
  have hs'4 : stepByteNoFuel bp' s3o = .pure .op_literal s4o := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s3o, stepCode, hins'3, stepInstr, stepOp,
               storeTop, s4o, fr4o, resVal]
    cases cand.vt <;> rfl
  have hnt4o : ¬ s4o.isTerminal := by rintro ⟨_, hout⟩; simp [s4o] at hout
  have hfr4o_pc : fr4o.pc = some (code, 4) := rfl
  have hjump_4o : jump ({ fr4o with pc := some (code, 5) } : Frame) 8 = frFinal := by
    simp [fr4o, frFinal, jump, Frame.setLocal]
  have hs'5 : stepByteNoFuel bp' s4o = .pure .exit_branch_true sFinal := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s4o, stepCode, hfr4o_pc, hins'4,
               stepInstr, stepFused, stepOpt, hjump_4o, sFinal]

  exact ⟨.succ hnt8b hs9b (.succ hnt9b hs10b (.succ hnt10b hs11b (.zero sFinal))),
         .succ hnt2o hs'3 (.succ hnt3o hs'4 (.succ hnt4o hs'5 (.zero sFinal)))⟩

set_option maxHeartbeats 800000 in
theorem joinCall_hit_false
    {bp : BProgram} {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {cand : JoinCallCand} {joinFn : BFunction}
    (hm : s.mode = .running)
    (hjoin : bp.getFunction cand.joinCode = some joinFn)
    (hjoin_c : joinFn.code =
      [.branch 0 1 3, .literal 1 cand.vt, .ret 1, .literal 2 cand.vf, .ret 2])
    (hins'2 : (optimizeJoinCalls bp).instrAt code 2 = some (.branch cand.c0 3 5))
    (hins'5 : (optimizeJoinCalls bp).instrAt code 5 = some (.literal cand.dst cand.vf))
    (hins'6 : (optimizeJoinCalls bp).instrAt code 6 = some (.jump 8))
    (hev : s.currentEvidence = fr.evidence)
    (hb : cand.b = false) :
    let bp' := optimizeJoinCalls bp
    let frJ0 : Frame :=
      { block := default, atIdx := 0, locals := [(0, .bool cand.b)],
        vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
        pc := some (cand.joinCode, 0) }
    let s8b : State :=
      { s with mode := .running, frames := frJ0 :: { fr with pc := some (code, 8) } :: rest }
    let fr2o : Frame :=
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.c0 (.bool cand.b)
    let s2o : State := { s with frames := fr2o :: rest }
    let resVal := litVal cand.vf
    let frFinal := ({ fr with pc := some (code, 8) } : Frame).setLocal cand.dst resVal
    let sFinal : State := { s with mode := .running, frames := frFinal :: rest }
    PureChain (stepByteNoFuel bp) 3 s8b sFinal ∧
    PureChain (stepByteNoFuel bp') 3 s2o sFinal := by
  intro bp' frJ0 s8b fr2o s2o resVal frFinal sFinal
  have hfilt_v : List.filter (fun v : VarSlot => !([] : List VarId).contains v.id) s.vars = s.vars := by
    simp
  have hfilt_i : List.filter (fun i : IterSlot => !([] : List IterId).contains i.id) s.iters = s.iters := by
    simp
  have hj0 : bp.instrAt cand.joinCode 0 = some (.branch 0 1 3) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]
  have hj3 : bp.instrAt cand.joinCode 3 = some (.literal 2 cand.vf) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]
  have hj4 : bp.instrAt cand.joinCode 4 = some (.ret 2) := by
    simp [BProgram.instrAt, hjoin, hjoin_c]

  have hnt8b : ¬ s8b.isTerminal := by rintro ⟨_, hout⟩; simp [s8b] at hout
  let frJ3 : Frame :=
    { block := default, atIdx := 0, locals := [],
      vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
      pc := some (cand.joinCode, 3) }
  let s9b : State :=
    { s with mode := .running, frames := frJ3 :: { fr with pc := some (code, 8) } :: rest }
  have hs9b : stepByteNoFuel bp s8b = .pure .exit_branch_false s9b := by
    simp only [stepByteNoFuel, stepNoFuel, s8b, stepCode, frJ0, hj0, stepInstr,
               Frame.takeLocal, Frame.takeLocal.removeFirst, List.find?, beq_self_eq_true,
               Option.map_some, ↓reduceIte, hb, branchOn, jump, s9b, frJ3]
  have hnt9b : ¬ s9b.isTerminal := by rintro ⟨_, hout⟩; simp [s9b] at hout

  let frJ4 : Frame :=
    { block := default, atIdx := 0, locals := [(2, resVal)],
      vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
      pc := some (cand.joinCode, 4) }
  let s10b : State :=
    { s with mode := .running, frames := frJ4 :: { fr with pc := some (code, 8) } :: rest }
  have hs10b : stepByteNoFuel bp s9b = .pure .op_literal s10b := by
    simp only [stepByteNoFuel, stepNoFuel, s9b, stepCode, frJ3, hj3, stepInstr, stepOp,
               storeTop, Frame.setLocal, s10b, frJ4, resVal]
    cases cand.vf <;> rfl
  have hnt10b : ¬ s10b.isTerminal := by rintro ⟨_, hout⟩; simp [s10b] at hout

  have htake_j4 :
      ({ frJ4 with pc := some (cand.joinCode, 5) } : Frame).takeLocal 2 =
        some (resVal,
          { block := default, atIdx := 0, locals := [],
            vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
            pc := some (cand.joinCode, 5) }) := by
    simp [frJ4, Frame.takeLocal, Frame.takeLocal.removeFirst]
  have hs11b : stepByteNoFuel bp s10b = .pure .exit_return sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s10b, stepCode, frJ4, hj4, stepInstr,
               htake_j4, returnFrom, resVal, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
               releaseFrameResources, List.map_nil, Heap.dropVals, List.foldl_nil,
               List.filterMap_nil, hfilt_v, hfilt_i, List.head?_cons, Option.bind_some,
               ← hev, stepReturn, deliverToFrame, sFinal, frFinal]
    cases s; dsimp only at hm; subst hm; rfl

  have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o, hm] at hout
  have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
  have hfr2o_adv : { fr2o with pc := some (code, 3) } =
      ({ fr with pc := some (code, 3) } : Frame).setLocal cand.c0 (.bool cand.b) := by
    cases fr; rfl
  let s3o : State :=
    { s with mode := .running, frames := { fr with pc := some (code, 5) } :: rest }
  have hs'3 : stepByteNoFuel bp' s2o = .pure .exit_branch_false s3o := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv,
               stepInstr, takeLocal_setLocal_self, hb, branchOn, jump, s3o]
    cases fr; cases s; dsimp only at hm; subst hm; rfl
  have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o] at hout

  let fr4o := ({ fr with pc := some (code, 6) } : Frame).setLocal cand.dst resVal
  let s4o : State := { s with mode := .running, frames := fr4o :: rest }
  have hs'4 : stepByteNoFuel bp' s3o = .pure .op_literal s4o := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s3o, stepCode, hins'5, stepInstr, stepOp,
               storeTop, s4o, fr4o, resVal]
    cases cand.vf <;> rfl
  have hnt4o : ¬ s4o.isTerminal := by rintro ⟨_, hout⟩; simp [s4o] at hout
  have hfr4o_pc : fr4o.pc = some (code, 6) := rfl
  have hjump_4o : jump ({ fr4o with pc := some (code, 7) } : Frame) 8 = frFinal := by
    simp [fr4o, frFinal, jump, Frame.setLocal]
  have hs'5 : stepByteNoFuel bp' s4o = .pure .exit_branch_true sFinal := by
    simp only [bp', stepByteNoFuel, stepNoFuel, s4o, stepCode, hfr4o_pc, hins'6,
               stepInstr, stepFused, stepOpt, hjump_4o, sFinal]

  exact ⟨.succ hnt8b hs9b (.succ hnt9b hs10b (.succ hnt10b hs11b (.zero sFinal))),
         .succ hnt2o hs'3 (.succ hnt3o hs'4 (.succ hnt4o hs'5 (.zero sFinal)))⟩

end Flick.Bytecode
