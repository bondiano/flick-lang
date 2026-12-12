import Formal.Bytecode.Opt.DirectCall.Defs

/-!
# Staging Prefix Lemmas for Direct Calls (`pc = 0 -> 6` / `0 -> 4`) (`#1819`)

Proves the 6-step baseline literal/dup/drop prefix (`directCall_stage_base`)
and the 4-step optimized literal/move prefix (`directCall_stage_opt`) shared
by the non-tail and tail branches of `directCall_entry_macro`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Builds the staged frame holding `a0 := litVal v0` and `a1 := litVal v1` at `pc`. -/
def stagedDirectFrame (fr : Frame) (code pc : Nat) (cand : DirectCallCand) : Frame :=
  (({ fr with pc := some (code, pc) } : Frame).setLocal
    cand.a0 (litVal cand.v0)).setLocal cand.a1 (litVal cand.v1)

theorem directCall_stage_base {bp : BProgram}
    {s sFinal : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : DirectCallCand} {k : Nat}
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : directCallCandidate bp bf = some cand)
    (hrest_steps : PureChain (stepByteNoFuel bp) k
      { s with frames := stagedDirectFrame fr code 6 cand :: rest } sFinal) :
    PureChain (stepByteNoFuel bp) (k + 6) s sFinal := by
  obtain ⟨hbf_code, hne0, hne1, _, _, _, _⟩ := directCallCandidate_spec hcand
  have hins0 : bp.instrAt code 0 = some (.literal cand.t0 cand.v0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins1 : bp.instrAt code 1 = some (.dup cand.t0 cand.a0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins2 : bp.instrAt code 2 = some (.drop cand.t0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins3 : bp.instrAt code 3 = some (.literal cand.t1 cand.v1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.dup cand.t1 cand.a1) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins5 : bp.instrAt code 5 = some (.drop cand.t1) := by
    simp [BProgram.instrAt, hfn, hbf_code]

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
    cand.t0 (litVal cand.v0)).setLocal cand.a0 (litVal cand.v0)
  let s2b : State := { s with frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .instr_dup s2b := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s2b, fr2b]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.t0 (litVal cand.v0)).setLocal cand.a0 (litVal cand.v0) := by
    cases fr; rfl

  let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal cand.a0 (litVal cand.v0)
  let s3b : State := { s with frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne0,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s3b, fr3b]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ({ fr with pc := some (code, 4) } : Frame).setLocal cand.a0 (litVal cand.v0) := by
    cases fr; rfl

  let fr4b := (({ fr with pc := some (code, 4) } : Frame).setLocal
    cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1)
  let s4b : State := { s with frames := fr4b :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .op_literal s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, stepOp, storeTop, s4b, fr4b]
    cases cand.v1 <;> rfl
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      (({ fr with pc := some (code, 5) } : Frame).setLocal
        cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1) := by
    cases fr; rfl

  let fr5b := ((({ fr with pc := some (code, 5) } : Frame).setLocal
    cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1)).setLocal cand.a1 (litVal cand.v1)
  let s5b : State := { s with frames := fr5b :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .instr_dup s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s5b, fr5b]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b, hm] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      ((({ fr with pc := some (code, 6) } : Frame).setLocal
        cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1)).setLocal cand.a1 (litVal cand.v1) := by
    cases fr; rfl

  let s6b : State := { s with frames := stagedDirectFrame fr code 6 cand :: rest }
  have hs6b : stepByteNoFuel bp s5b = .pure .instr_drop s6b := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, hm, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne1,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s6b, stagedDirectFrame]
  exact .succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b
    (.succ hnt3b hs4b (.succ hnt4b hs5b (.succ hnt5b hs6b hrest_steps)))))

theorem directCall_stage_opt {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true)
    {s sFinal : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : DirectCallCand} {k : Nat}
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : directCallCandidate bp bf = some cand)
    (hrest_steps : PureChain (stepByteNoFuel (optimizeDirectCalls bp)) k
      { s with frames := stagedDirectFrame fr code 4 cand :: rest } sFinal) :
    PureChain (stepByteNoFuel (optimizeDirectCalls bp)) (k + 4) s sFinal := by
  let bp' := optimizeDirectCalls bp
  have hfn' : bp'.getFunction code = some (optimizeDirectCallFn bp bf) := by
    rw [getFunction_optimizeDirectCalls hcan code, hfn]; rfl
  have hins'0 : bp'.instrAt code 0 = some (.literal cand.t0 cand.v0) := by
    simp [BProgram.instrAt, hfn', optimizeDirectCallFn, hcand]
  have hins'1 : bp'.instrAt code 1 = some (.move cand.a0 cand.t0) := by
    simp [BProgram.instrAt, hfn', optimizeDirectCallFn, hcand]
  have hins'2 : bp'.instrAt code 2 = some (.literal cand.t1 cand.v1) := by
    simp [BProgram.instrAt, hfn', optimizeDirectCallFn, hcand]
  have hins'3 : bp'.instrAt code 3 = some (.move cand.a1 cand.t1) := by
    simp [BProgram.instrAt, hfn', optimizeDirectCallFn, hcand]

  let fr1b := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.t0 (litVal cand.v0)
  let s1b : State := { s with frames := fr1b :: rest }
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1b := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, storeTop, s1b, fr1b]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
  have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
  have hfr1b_adv : { fr1b with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.t0 (litVal cand.v0) := by
    cases fr; rfl

  let fr2o := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.a0 (litVal cand.v0)
  let s2o : State := { s with frames := fr2o :: rest }
  have hs'2 : stepByteNoFuel bp' s1b = .pure .instr_dup s2o := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins'1, hfr1b_adv,
               stepInstr, stepFused, stepOpt, takeLocal_setLocal_self,
               isReuseTokenVal_litVal, Bool.false_eq_true, ↓reduceIte, storeTop, s2o, fr2o]
  have hnt2o : ¬ s2o.isTerminal := by rintro ⟨_, hout⟩; simp [s2o, hm] at hout
  have hfr2o_pc : fr2o.pc = some (code, 2) := rfl
  have hfr2o_adv : { fr2o with pc := some (code, 3) } =
      ({ fr with pc := some (code, 3) } : Frame).setLocal cand.a0 (litVal cand.v0) := by
    cases fr; rfl

  let fr3o := (({ fr with pc := some (code, 3) } : Frame).setLocal
    cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1)
  let s3o : State := { s with frames := fr3o :: rest }
  have hs'3 : stepByteNoFuel bp' s2o = .pure .op_literal s3o := by
    simp only [stepByteNoFuel, stepNoFuel, s2o, hm, stepCode, hfr2o_pc, hins'2, hfr2o_adv,
               stepInstr, stepOp, storeTop, s3o, fr3o]
    cases cand.v1 <;> rfl
  have hnt3o : ¬ s3o.isTerminal := by rintro ⟨_, hout⟩; simp [s3o, hm] at hout
  have hfr3o_pc : fr3o.pc = some (code, 3) := rfl
  have hfr3o_adv : { fr3o with pc := some (code, 4) } =
      (({ fr with pc := some (code, 4) } : Frame).setLocal
        cand.a0 (litVal cand.v0)).setLocal cand.t1 (litVal cand.v1) := by
    cases fr; rfl

  let s4o : State := { s with frames := stagedDirectFrame fr code 4 cand :: rest }
  have hs'4 : stepByteNoFuel bp' s3o = .pure .instr_dup s4o := by
    simp only [stepByteNoFuel, stepNoFuel, s3o, hm, stepCode, hfr3o_pc, hins'3, hfr3o_adv,
               stepInstr, stepFused, stepOpt, takeLocal_setLocal_self,
               isReuseTokenVal_litVal, Bool.false_eq_true, ↓reduceIte, storeTop, s4o, stagedDirectFrame]
  exact .succ hnt hs'1 (.succ hnt1b hs'2 (.succ hnt2o hs'3 (.succ hnt3o hs'4 hrest_steps)))

end Flick.Bytecode
