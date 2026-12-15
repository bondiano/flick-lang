import Formal.Bytecode.Opt.JoinCalls.StepHit

/-!
# Entry Macro-Step Lemma for Intra-Frame Join-Call Splicing (`pc = 0 -> 8` / fallback `7`) (`#1855`)

Proves that at `pc = 0` of a function matching `joinCallCandidate bp bf`:
- when `s.currentEvidence = fr.evidence`, the 11-step call+branch+return sequence
  in `bp` matches the 5-step intra-frame `.guardInlined -> .branch -> .literal ->
  .jump 8` sequence in `optimizeJoinCalls bp`, reaching the exact same state `sFinal`
  at `pc = 8` with `StateSafe (IsJoinCallMidPc bp) sFinal`;
- when `s.currentEvidence ≠ fr.evidence`, the 7-step staging sequence in `bp`
  matches the 2-step `.literal -> .guardInlined (miss -> 7)` sequence in
  `optimizeJoinCalls bp`, reaching the exact same fallback state `s7b` at `pc = 7`
  (`IsJoinCallMidPc` only excludes `1..6`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 800000 in
theorem joinCall_entry_macro {bp : BProgram}
    (hcan : canOptimizeJoinCalls bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : JoinCallCand}
    (hs : StateSafe (IsJoinCallMidPc bp) s)
    (hrest_s : FramesSafe (IsJoinCallMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : joinCallCandidate bp bf = some cand) :
    MacroCase bp (optimizeJoinCalls bp)
      (fun x y => x = y ∧ StateSafe (IsJoinCallMidPc bp) x) s s := by
  let bp' := optimizeJoinCalls bp
  have hfn' : bp'.getFunction code = some (optimizeJoinCallFn bp bf) := by
    rw [getFunction_optimizeJoinCalls hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne0, hne1, hne2,
          ⟨joinFn, hjoin, hjoin_p, hjoin_c⟩, _⟩ := joinCallCandidate_spec hcand

  have hsh_join : bp.shell.getFunction cand.joinCode =
      some { params := [0], body := default } := by
    rw [shell_getFunction_eq, hjoin]; simp [hjoin_p]
  have hbc : bp.shell.bytecode = true := rfl

  have hdup_b : ∀ h : Heap, h.dupVal dropFuelConst (.bool cand.b) = h := by
    intro h; exact dupVal_litVal dropFuelConst h (.bool cand.b)
  have hdrop_b : ∀ h : Heap, h.dropVal dropFuelConst (.bool cand.b) = h := by
    intro h; exact dropVal_litVal dropFuelConst h (.bool cand.b)

  have hins0 : bp.instrAt code 0 = some (.literal cand.t0 (.bool cand.b)) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins1 : bp.instrAt code 1 = some (.dup cand.t0 cand.b0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins2 : bp.instrAt code 2 = some (.drop cand.t0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins3 : bp.instrAt code 3 = some (.dup cand.b0 cand.b1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.drop cand.b0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins5 : bp.instrAt code 5 = some (.dup cand.b1 cand.c0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins6 : bp.instrAt code 6 = some (.drop cand.b1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins7 : bp.instrAt code 7 = some (.call cand.dst cand.joinCode [cand.c0]) := by
    simp [BProgram.instrAt, hfn, hbf_code]

  have hins'0 : bp'.instrAt code 0 = some (.literal cand.c0 (.bool cand.b)) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'1 : bp'.instrAt code 1 = some (.guardInlined none 7) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'2 : bp'.instrAt code 2 = some (.branch cand.c0 3 5) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'3 : bp'.instrAt code 3 = some (.literal cand.dst cand.vt) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'4 : bp'.instrAt code 4 = some (.jump 8) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'5 : bp'.instrAt code 5 = some (.literal cand.dst cand.vf) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]
  have hins'6 : bp'.instrAt code 6 = some (.jump 8) := by
    simp [BProgram.instrAt, hfn', optimizeJoinCallFn, hcand]

  -- Base staging steps 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 7 in `bp`.
  let fr1b := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.t0 (.bool cand.b)
  let s1b : State := { s with frames := fr1b :: rest }
  have hs1b : stepByteNoFuel bp s = .pure .op_literal s1b := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0, stepInstr, stepOp,
               storeTop, s1b, fr1b]
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
  have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
  have hfr1b_adv : { fr1b with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.t0 (.bool cand.b) := by
    cases fr; rfl

  let fr2b := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.t0 (.bool cand.b)).setLocal cand.b0 (.bool cand.b)
  let s2b : State := { s with frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .instr_dup s2b := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal, hdup_b,
               storeTop, s2b, fr2b]
    rfl
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.t0 (.bool cand.b)).setLocal cand.b0 (.bool cand.b) := by
    cases fr; rfl

  let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal cand.b0 (.bool cand.b)
  let s3b : State := { s with frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne0,
               takeLocal_setLocal_self, Option.map_some, hdrop_b, s3b, fr3b]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ({ fr with pc := some (code, 4) } : Frame).setLocal cand.b0 (.bool cand.b) := by
    cases fr; rfl

  let fr4b := (({ fr with pc := some (code, 4) } : Frame).setLocal
    cand.b0 (.bool cand.b)).setLocal cand.b1 (.bool cand.b)
  let s4b : State := { s with frames := fr4b :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .instr_dup s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal, hdup_b,
               storeTop, s4b, fr4b]
    rfl
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      (({ fr with pc := some (code, 5) } : Frame).setLocal
        cand.b0 (.bool cand.b)).setLocal cand.b1 (.bool cand.b) := by
    cases fr; rfl

  let fr5b := ({ fr with pc := some (code, 5) } : Frame).setLocal cand.b1 (.bool cand.b)
  let s5b : State := { s with frames := fr5b :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .instr_drop s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne1,
               takeLocal_setLocal_self, Option.map_some, hdrop_b, s5b, fr5b]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b, hm] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      ({ fr with pc := some (code, 6) } : Frame).setLocal cand.b1 (.bool cand.b) := by
    cases fr; rfl

  let fr6b := (({ fr with pc := some (code, 6) } : Frame).setLocal
    cand.b1 (.bool cand.b)).setLocal cand.c0 (.bool cand.b)
  let s6b : State := { s with frames := fr6b :: rest }
  have hs6b : stepByteNoFuel bp s5b = .pure .instr_dup s6b := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, hm, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal, hdup_b,
               storeTop, s6b, fr6b]
    rfl
  have hnt6b : ¬ s6b.isTerminal := by rintro ⟨_, hout⟩; simp [s6b, hm] at hout
  have hfr6b_pc : fr6b.pc = some (code, 6) := rfl
  have hfr6b_adv : { fr6b with pc := some (code, 7) } =
      (({ fr with pc := some (code, 7) } : Frame).setLocal
        cand.b1 (.bool cand.b)).setLocal cand.c0 (.bool cand.b) := by
    cases fr; rfl

  let fr7b := ({ fr with pc := some (code, 7) } : Frame).setLocal cand.c0 (.bool cand.b)
  let s7b : State := { s with frames := fr7b :: rest }
  have hs7b : stepByteNoFuel bp s6b = .pure .instr_drop s7b := by
    simp only [stepByteNoFuel, stepNoFuel, s6b, hm, stepCode, hfr6b_pc, hins6, hfr6b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne2,
               takeLocal_setLocal_self, Option.map_some, hdrop_b, s7b, fr7b]

  -- Optimized initial step 0: `.literal c0 (.bool b)`
  let fr1o := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.c0 (.bool cand.b)
  let s1o : State := { s with frames := fr1o :: rest }
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1o := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0, stepInstr, stepOp,
               storeTop, s1o, fr1o]
  have hnt1o : ¬ s1o.isTerminal := by rintro ⟨_, hout⟩; simp [s1o, hm] at hout
  have hfr1o_pc : fr1o.pc = some (code, 1) := rfl
  have hfr1o_ev : fr1o.evidence = fr.evidence := by cases fr; rfl

  have hsafe_at (pcOut : Nat) (hpcOut : pcOut ≥ 7) (outFr : Frame)
      (hpc_eq : outFr.pc = some (code, pcOut)) :
      StateSafe (IsJoinCallMidPc bp) { s with frames := outFr :: rest } := by
    refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
    intro g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c₂ pc₂ hpc₂ ⟨⟨_, hle6⟩, _⟩
      rw [hpc_eq] at hpc₂; injection hpc₂ with hEq
      have hpc_val : pcOut = pc₂ := congrArg Prod.snd hEq
      omega
    · exact hrest_s g hg

  by_cases hev : s.currentEvidence = fr.evidence
  · have hev_dec : decide (s.currentEvidence = fr.evidence) = true := decide_eq_true hev
    have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b, hm] at hout
    have hfr7b_pc : fr7b.pc = some (code, 7) := rfl
    have hfr7b_adv : { fr7b with pc := some (code, 8) } =
        ({ fr with pc := some (code, 8) } : Frame).setLocal cand.c0 (.bool cand.b) := by
      cases fr; rfl

    let frJ0 : Frame :=
      { block := default, atIdx := 0, locals := [(0, .bool cand.b)],
        vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
        pc := some (cand.joinCode, 0) }
    let s8b : State :=
      { s with mode := .running, frames := frJ0 :: { fr with pc := some (code, 8) } :: rest }
    have hs8b : stepByteNoFuel bp s7b = .pure .op_call s8b := by
      simp only [stepByteNoFuel, stepNoFuel, s7b, hm, stepCode, hfr7b_pc, hins7, hfr7b_adv,
                 stepInstr, stepOp, takeLocals, takeLocal_setLocal_self,
                 pushCallFrame, hsh_join, Program.enterFrame, hbc, List.length_cons,
                 List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 List.zip_cons_cons, List.zip_nil_right, s8b, frJ0]

    let fr2o : Frame := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.c0 (.bool cand.b)
    let s2o : State := { s with frames := fr2o :: rest }
    have hs'2_hit : stepByteNoFuel bp' s1o = .pure .op_apply s2o := by
      simp only [stepByteNoFuel, stepNoFuel, s1o, hm, stepCode, hfr1o_pc, hins'1,
                 stepInstr, stepFused, stepOpt, hfr1o_ev, hev_dec, ↓reduceIte, s2o, fr2o, fr1o]
      cases fr; rfl

    cases hb : cand.b with
    | true =>
        let resVal := litVal cand.vt
        let frFinal := ({ fr with pc := some (code, 8) } : Frame).setLocal cand.dst resVal
        let sFinal : State := { s with mode := .running, frames := frFinal :: rest }
        have hm_eq : sFinal = { s with frames := frFinal :: rest } := by
          cases s; dsimp only at hm; subst hm; rfl
        have hfinal_safe : StateSafe (IsJoinCallMidPc bp) sFinal :=
          hm_eq ▸ hsafe_at 8 (by decide) frFinal (by simp [frFinal, Frame.setLocal])
        obtain ⟨hchain_b, hchain_o⟩ :=
          joinCall_hit_true hm hjoin hjoin_c hins'2 hins'3 hins'4 hev hb
        exact .pure
          (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
            (.succ hnt4b hs5b (.succ hnt5b hs6b (.succ hnt6b hs7b (.succ hnt7b hs8b
              hchain_b))))))))
          (.succ hnt hs'1 (.succ hnt1o hs'2_hit hchain_o))
          ⟨rfl, hfinal_safe⟩
    | false =>
        let resVal := litVal cand.vf
        let frFinal := ({ fr with pc := some (code, 8) } : Frame).setLocal cand.dst resVal
        let sFinal : State := { s with mode := .running, frames := frFinal :: rest }
        have hm_eq : sFinal = { s with frames := frFinal :: rest } := by
          cases s; dsimp only at hm; subst hm; rfl
        have hfinal_safe : StateSafe (IsJoinCallMidPc bp) sFinal :=
          hm_eq ▸ hsafe_at 8 (by decide) frFinal (by simp [frFinal, Frame.setLocal])
        obtain ⟨hchain_b, hchain_o⟩ :=
          joinCall_hit_false hm hjoin hjoin_c hins'2 hins'5 hins'6 hev hb
        exact .pure
          (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
            (.succ hnt4b hs5b (.succ hnt5b hs6b (.succ hnt6b hs7b (.succ hnt7b hs8b
              hchain_b))))))))
          (.succ hnt hs'1 (.succ hnt1o hs'2_hit hchain_o))
          ⟨rfl, hfinal_safe⟩
  · have hev_dec : decide (s.currentEvidence = fr.evidence) = false := decide_eq_false hev
    have hs'2_miss : stepByteNoFuel bp' s1o = .pure .op_apply s7b := by
      simp only [stepByteNoFuel, stepNoFuel, s1o, hm, stepCode, hfr1o_pc, hins'1,
                 stepInstr, stepFused, stepOpt, hfr1o_ev, hev_dec, Bool.false_eq_true,
                 ↓reduceIte, jump, Option.map_some, s7b, fr7b, fr1o]
      cases fr; rfl
    have h7_safe : StateSafe (IsJoinCallMidPc bp) s7b :=
      hsafe_at 7 (by decide) fr7b (by simp [fr7b, Frame.setLocal])
    exact .pure
      (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
        (.succ hnt4b hs5b (.succ hnt5b hs6b (.succ hnt6b hs7b (.zero s7b))))))))
      (.succ hnt hs'1 (.succ hnt1o hs'2_miss (.zero s7b)))
      ⟨rfl, h7_safe⟩

end Flick.Bytecode
