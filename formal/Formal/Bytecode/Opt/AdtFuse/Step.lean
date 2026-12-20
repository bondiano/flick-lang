import Formal.Bytecode.Opt.AdtFuse.ProjDrop

/-!
# Entry Macro-Step Lemma for Fused `Option` Combinator Chains (`#2115`)

Proves that at `pc = 0` of a function matching `adtFuseCandidate bf`, each of
`someFold`, `noneFold`, and `boolFold` steps in `bp` and `optimizeAdtFuse bp`
to the exact same state with `StateSafe`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem dropVal_agg_one_lit (h : Heap) (tag ord : Nat) (v0 : LitVal) :
    h.dropVal dropFuelConst (.agg tag ord [litVal v0]) = h := by
  unfold dropFuelConst
  simp only [Heap.dropVal]
  cases v0 <;> rfl

private theorem dropVal_agg_nil (h : Heap) (tag ord : Nat) :
    h.dropVal dropFuelConst (.agg tag ord []) = h := by
  unfold dropFuelConst
  rfl

set_option maxHeartbeats 600000 in
/-- At `pc = 0` of a function matching `adtFuseCandidate bf`, `bp` and
`optimizeAdtFuse bp` reach the exact same post-fusion state. -/
theorem adtFuse_entry_macro {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : AdtFuseCand}
    (hs : StateSafe (IsAdtFuseMidPc bp) s)
    (hrest_s : FramesSafe (IsAdtFuseMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : adtFuseCandidate bf = some cand) :
    MacroCase bp (optimizeAdtFuse bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsAdtFuseMidPc bp) x)) s s := by
  let bp' := optimizeAdtFuse bp
  have hfn' : bp'.getFunction code = some (optimizeAdtFuseFn bf) := by
    rw [getFunction_optimizeAdtFuse hcan code, hfn]; rfl
  obtain ⟨hspec, _⟩ := adtFuseCandidate_spec hcand

  cases cand with
  | projDropFold _ _ _ _ _ _ =>
      exact adtFuse_entry_macro_projDrop hcan hs hrest_s hnt hm hfr hpc hfn hcand
  | someFold a0 v0 opt tag dst restCode =>
      dsimp only [AdtFuseSpec] at hspec
      have hins0 : bp.instrAt code 0 = some (.literal a0 v0) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins1 : bp.instrAt code 1 =
          some (.construct opt tag [a0] [] .aggregate none) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins2 : bp.instrAt code 2 = some (.projectOwned dst opt 0) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins3 : bp.instrAt code 3 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins'0 : bp'.instrAt code 0 = some (.literal dst v0) := by
        simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]
      have hins'1 : bp'.instrAt code 1 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]

      have hdup_v : ∀ h : Heap, h.dupVal dropFuelConst (litVal v0) = h :=
        fun h => dupVal_litVal dropFuelConst h v0
      have hdrop_agg : ∀ h : Heap, h.dropVal dropFuelConst (.agg tag 1 [litVal v0]) = h :=
        fun h => dropVal_agg_one_lit h tag 1 v0

      let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal a0 (litVal v0)
      let s1 : State := { s with frames := fr1 :: rest }
      have hs1 : stepByteNoFuel bp s = .pure .op_literal s1 := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, storeTop, s1, fr1]
        cases v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
      have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
      have hfr1_pc : fr1.pc = some (code, 1) := rfl
      have hfr1_adv : { fr1 with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal a0 (litVal v0) := by
        cases fr; rfl

      let vAgg : Val := .agg tag 1 [litVal v0]
      let fr2 := ({ fr with pc := some (code, 2) } : Frame).setLocal opt vAgg
      let s2 : State := { s with frames := fr2 :: rest }
      have hs2 : stepByteNoFuel bp s1 = .pure .op_construct_with_dicts s2 := by
        simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
                   stepInstr, stepOp, stepConstruct, List.append_nil, takeLocals,
                   takeLocal_setLocal_self, List.length_cons, List.length_nil,
                   storeTop, s2, fr2, vAgg]
      have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
      have hfr2_pc : fr2.pc = some (code, 2) := rfl
      have hfr2_adv : { fr2 with pc := some (code, 3) } =
          ({ fr with pc := some (code, 3) } : Frame).setLocal opt vAgg := by
        cases fr; rfl

      let fr3 := ({ fr with pc := some (code, 3) } : Frame).setLocal dst (litVal v0)
      let s3 : State := { s with frames := fr3 :: rest }
      have hs3 : stepByteNoFuel bp s2 = .pure .op_project s3 := by
        simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2, hfr2_adv,
                   stepInstr, stepFused, takeLocal_setLocal_self, projectField,
                   List.getElem?_cons_zero, hdup_v, hdrop_agg, storeTop, s3, fr3, vAgg]
      have hnt3 : ¬ s3.isTerminal := by rintro ⟨_, hout⟩; simp [s3, hm] at hout
      have hfr3_pc : fr3.pc = some (code, 3) := rfl
      have hfr3_adv : { fr3 with pc := some (code, 4) } =
          ({ fr with pc := some (code, 4) } : Frame).setLocal dst (litVal v0) := by
        cases fr; rfl

      let frFinal := ({ fr with pc := some (code, 4) } : Frame).setLocal dst (litVal v0)
      let sFinal : State := { s with frames := frFinal :: rest }
      have hs4 : stepByteNoFuel bp s3 = .pure .exit_branch_true sFinal := by
        have hj4 : jump frFinal 4 = frFinal := by cases fr; rfl
        simp only [stepByteNoFuel, stepNoFuel, s3, hm, stepCode, hfr3_pc, hins3, hfr3_adv,
                   stepInstr, stepFused, stepOpt, hj4, sFinal, frFinal]

      let fr1' := ({ fr with pc := some (code, 1) } : Frame).setLocal dst (litVal v0)
      let s1' : State := { s with frames := fr1' :: rest }
      have ho1 : stepByteNoFuel bp' s = .pure .op_literal s1' := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepOp, storeTop, s1', fr1']
        cases v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
      have hnt1' : ¬ s1'.isTerminal := by rintro ⟨_, hout⟩; simp [s1', hm] at hout
      have hfr1'_pc : fr1'.pc = some (code, 1) := rfl
      have hfr1'_adv : { fr1' with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal dst (litVal v0) := by
        cases fr; rfl
      have ho2 : stepByteNoFuel bp' s1' = .pure .exit_branch_true sFinal := by
        have hj4' : jump (({ fr with pc := some (code, 2) } : Frame).setLocal dst (litVal v0)) 4 =
            frFinal := by cases fr; rfl
        simp only [stepByteNoFuel, stepNoFuel, s1', hm, stepCode, hfr1'_pc, hins'1, hfr1'_adv,
                   stepInstr, stepFused, stepOpt, hj4', sFinal, frFinal]

      have hsafe4 : StateSafe (IsAdtFuseMidPc bp) sFinal := by
        refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · intro c p hgp
          have hpc4 : frFinal.pc = some (code, 4) := by cases fr; rfl
          rw [hpc4] at hgp; injection hgp with hcp; injection hcp with _ hp4
          subst hp4; rintro ⟨⟨_, h3⟩, _⟩; omega
        · exact hrest_s g hg'
      exact .pure
        (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3 (.succ hnt3 hs4 (.zero sFinal)))))
        (.succ hnt ho1 (.succ hnt1' ho2 (.zero sFinal)))
        ⟨rfl, Or.inr hsafe4⟩

  | noneFold opt tag dst defVal restCode =>
      dsimp only [AdtFuseSpec] at hspec
      have hins0 : bp.instrAt code 0 =
          some (.construct opt tag [] [] .aggregate none) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins1 : bp.instrAt code 1 = some (.drop opt) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins2 : bp.instrAt code 2 = some (.literal dst defVal) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins3 : bp.instrAt code 3 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn, hspec]
      have hins'0 : bp'.instrAt code 0 = some (.literal dst defVal) := by
        simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]
      have hins'1 : bp'.instrAt code 1 = some (.jump 4) := by
        simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]

      have hdrop_n : ∀ h : Heap, h.dropVal dropFuelConst (.agg tag 0 []) = h :=
        fun h => dropVal_agg_nil h tag 0

      let vNone : Val := .agg tag 0 []
      let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal opt vNone
      let s1 : State := { s with frames := fr1 :: rest }
      have hs1 : stepByteNoFuel bp s = .pure .op_construct_with_dicts s1 := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, stepConstruct, List.append_nil, takeLocals,
                   List.length_nil, storeTop, s1, fr1, vNone]
      have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
      have hfr1_pc : fr1.pc = some (code, 1) := rfl
      have hfr1_adv : { fr1 with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal opt vNone := by
        cases fr; rfl

      let fr2 : Frame := { fr with pc := some (code, 2) }
      let s2 : State := { s with frames := fr2 :: rest }
      have hs2 : stepByteNoFuel bp s1 = .pure .instr_drop s2 := by
        simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
                   stepInstr, takeLocal_setLocal_self, hdrop_n, s2, fr2, vNone]
      have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
      have hfr2_pc : fr2.pc = some (code, 2) := rfl

      let fr3 := ({ fr with pc := some (code, 3) } : Frame).setLocal dst (litVal defVal)
      let s3 : State := { s with frames := fr3 :: rest }
      have hs3 : stepByteNoFuel bp s2 = .pure .op_literal s3 := by
        simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2,
                   stepInstr, stepOp, storeTop, s3, fr3]
        cases defVal <;> rfl
      have hnt3 : ¬ s3.isTerminal := by rintro ⟨_, hout⟩; simp [s3, hm] at hout
      have hfr3_pc : fr3.pc = some (code, 3) := rfl
      have hfr3_adv : { fr3 with pc := some (code, 4) } =
          ({ fr with pc := some (code, 4) } : Frame).setLocal dst (litVal defVal) := by
        cases fr; rfl

      let frFinal := ({ fr with pc := some (code, 4) } : Frame).setLocal dst (litVal defVal)
      let sFinal : State := { s with frames := frFinal :: rest }
      have hs4 : stepByteNoFuel bp s3 = .pure .exit_branch_true sFinal := by
        have hj4 : jump frFinal 4 = frFinal := by cases fr; rfl
        simp only [stepByteNoFuel, stepNoFuel, s3, hm, stepCode, hfr3_pc, hins3, hfr3_adv,
                   stepInstr, stepFused, stepOpt, hj4, sFinal, frFinal]

      let fr1' := ({ fr with pc := some (code, 1) } : Frame).setLocal dst (litVal defVal)
      let s1' : State := { s with frames := fr1' :: rest }
      have ho1 : stepByteNoFuel bp' s = .pure .op_literal s1' := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepOp, storeTop, s1', fr1']
        cases defVal <;> (cases s; dsimp only at hm; subst hm; rfl)
      have hnt1' : ¬ s1'.isTerminal := by rintro ⟨_, hout⟩; simp [s1', hm] at hout
      have hfr1'_pc : fr1'.pc = some (code, 1) := rfl
      have hfr1'_adv : { fr1' with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal dst (litVal defVal) := by
        cases fr; rfl
      have ho2 : stepByteNoFuel bp' s1' = .pure .exit_branch_true sFinal := by
        have hj4' :
            jump (({ fr with pc := some (code, 2) } : Frame).setLocal dst (litVal defVal)) 4 =
            frFinal := by cases fr; rfl
        simp only [stepByteNoFuel, stepNoFuel, s1', hm, stepCode, hfr1'_pc, hins'1, hfr1'_adv,
                   stepInstr, stepFused, stepOpt, hj4', sFinal, frFinal]

      have hsafe4 : StateSafe (IsAdtFuseMidPc bp) sFinal := by
        refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · intro c p hgp
          have hpc4 : frFinal.pc = some (code, 4) := by cases fr; rfl
          rw [hpc4] at hgp; injection hgp with hcp; injection hcp with _ hp4
          subst hp4; rintro ⟨⟨_, h3⟩, _⟩; omega
        · exact hrest_s g hg'
      exact .pure
        (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3 (.succ hnt3 hs4 (.zero sFinal)))))
        (.succ hnt ho1 (.succ hnt1' ho2 (.zero sFinal)))
        ⟨rfl, Or.inr hsafe4⟩

  | boolFold b0 flag thenPc elsePc restCode =>
      obtain ⟨hcode, hthen_av, helse_av⟩ := hspec
      have hins0 : bp.instrAt code 0 = some (.literal b0 (.bool flag)) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins1 : bp.instrAt code 1 = some (.branch b0 2 3) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins2 : bp.instrAt code 2 = some (.jump thenPc) := by
        simp [BProgram.instrAt, hfn, hcode]
      have hins3 : bp.instrAt code 3 = some (.jump elsePc) := by
        simp [BProgram.instrAt, hfn, hcode]
      let chosen := if flag then thenPc else elsePc
      have hins'0 : bp'.instrAt code 0 = some (.jump chosen) := by
        simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand, chosen]

      let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal b0 (.bool flag)
      let s1 : State := { s with frames := fr1 :: rest }
      have hs1 : stepByteNoFuel bp s = .pure .op_literal s1 := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepOp, storeTop, s1, fr1]
      have hnt1 : ¬ s1.isTerminal := by rintro ⟨_, hout⟩; simp [s1, hm] at hout
      have hfr1_pc : fr1.pc = some (code, 1) := rfl
      have hfr1_adv : { fr1 with pc := some (code, 2) } =
          ({ fr with pc := some (code, 2) } : Frame).setLocal b0 (.bool flag) := by
        cases fr; rfl

      let frFinal : Frame := { fr with pc := some (code, chosen) }
      let sFinal : State := { s with frames := frFinal :: rest }
      have ho1 : stepByteNoFuel bp' s = .pure .exit_branch_true sFinal := by
        have hjc : jump { fr with pc := some (code, 1) } chosen = frFinal := by cases fr; rfl
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, hjc, sFinal, frFinal]
      have hsafe_chosen : StateSafe (IsAdtFuseMidPc bp) sFinal := by
        refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · intro c p hgp
          simp only [frFinal, Option.some.injEq, Prod.mk.injEq] at hgp
          rcases hgp with ⟨rfl, rfl⟩
          cases flag
          · exact not_adtFuseMid_of_avoids helse_av
          · exact not_adtFuseMid_of_avoids hthen_av
        · exact hrest_s g hg'

      cases flag with
      | true =>
          let fr2 : Frame := { fr with pc := some (code, 2) }
          let s2 : State := { s with frames := fr2 :: rest }
          have hs2 : stepByteNoFuel bp s1 = .pure .exit_branch_true s2 := by
            have hj2 : jump { fr with pc := some (code, 2) } 2 = fr2 := by cases fr; rfl
            simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
                       stepInstr, takeLocal_setLocal_self, branchOn, hj2, s2, fr2]
          have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
          have hfr2_pc : fr2.pc = some (code, 2) := rfl
          have hs3 : stepByteNoFuel bp s2 = .pure .exit_branch_true sFinal := by
            have hjt : jump { fr2 with pc := some (code, 2 + 1) } thenPc = frFinal := by
              cases fr; rfl
            simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2,
                       stepInstr, stepFused, stepOpt, hjt, sFinal]
          exact .pure
            (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3 (.zero sFinal))))
            (.succ hnt ho1 (.zero sFinal))
            ⟨rfl, Or.inr hsafe_chosen⟩
      | false =>
          let fr3 : Frame := { fr with pc := some (code, 3) }
          let s2 : State := { s with frames := fr3 :: rest }
          have hs2 : stepByteNoFuel bp s1 = .pure .exit_branch_false s2 := by
            have hj3 : jump { fr with pc := some (code, 2) } 3 = fr3 := by cases fr; rfl
            simp only [stepByteNoFuel, stepNoFuel, s1, hm, stepCode, hfr1_pc, hins1, hfr1_adv,
                       stepInstr, takeLocal_setLocal_self, branchOn, hj3, s2, fr3]
          have hnt2 : ¬ s2.isTerminal := by rintro ⟨_, hout⟩; simp [s2, hm] at hout
          have hfr3_pc : fr3.pc = some (code, 3) := rfl
          have hs3 : stepByteNoFuel bp s2 = .pure .exit_branch_true sFinal := by
            have hje : jump { fr3 with pc := some (code, 3 + 1) } elsePc = frFinal := by
              cases fr; rfl
            simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr3_pc, hins3,
                       stepInstr, stepFused, stepOpt, hje, sFinal]
          exact .pure
            (.succ hnt hs1 (.succ hnt1 hs2 (.succ hnt2 hs3 (.zero sFinal))))
            (.succ hnt ho1 (.zero sFinal))
            ⟨rfl, Or.inr hsafe_chosen⟩

end Flick.Bytecode
