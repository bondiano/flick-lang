import Formal.Bytecode.Opt.AdtFuse.Preservation

/-!
# Entry Macro-Step Lemma for `projDropFold` (`#2119`)

Proves that at `pc = 0` of a function matching `AdtFuseCand.projDropFold`
(`Construct` -> `Project` -> `Drop`, as produced by `Result.map`'s `Err` arm
after `Reuse` elimination), `bp` and `optimizeAdtFuse bp` reach the exact same
post-fusion state with `StateSafe`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem dropVal_agg_one_lit_pd (h : Heap) (tag ord : Nat) (v0 : LitVal) :
    h.dropVal dropFuelConst (.agg tag ord [litVal v0]) = h := by
  unfold dropFuelConst
  simp only [Heap.dropVal]
  cases v0 <;> rfl

set_option maxHeartbeats 600000 in
theorem adtFuse_entry_macro_projDrop {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {a0 : Nat} {v0 : LitVal} {opt tag dst : Nat} {restCode : List BInstr}
    (hs : StateSafe (IsAdtFuseMidPc bp) s)
    (hrest_s : FramesSafe (IsAdtFuseMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : adtFuseCandidate bf = some (.projDropFold a0 v0 opt tag dst restCode)) :
    MacroCase bp (optimizeAdtFuse bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsAdtFuseMidPc bp) x)) s s := by
  let bp' := optimizeAdtFuse bp
  have hfn' : bp'.getFunction code = some (optimizeAdtFuseFn bf) := by
    rw [getFunction_optimizeAdtFuse hcan code, hfn]; rfl
  obtain ⟨⟨hcode, hne⟩, _⟩ := adtFuseCandidate_spec hcand

  have hins0 : bp.instrAt code 0 = some (.literal a0 v0) := by
    simp [BProgram.instrAt, hfn, hcode]
  have hins1 : bp.instrAt code 1 =
      some (.construct opt tag [a0] [] .aggregate none) := by
    simp [BProgram.instrAt, hfn, hcode]
  have hins2 : bp.instrAt code 2 = some (.project dst opt 0) := by
    simp [BProgram.instrAt, hfn, hcode]
  have hins3 : bp.instrAt code 3 = some (.drop opt) := by
    simp [BProgram.instrAt, hfn, hcode]
  have hins'0 : bp'.instrAt code 0 = some (.literal dst v0) := by
    simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]
  have hins'1 : bp'.instrAt code 1 = some (.jump 4) := by
    simp [BProgram.instrAt, hfn', optimizeAdtFuseFn, hcand]

  have hdup_v : ∀ h : Heap, h.dupVal dropFuelConst (litVal v0) = h :=
    fun h => dupVal_litVal dropFuelConst h v0
  have hdrop_agg : ∀ h : Heap, h.dropVal dropFuelConst (.agg tag 1 [litVal v0]) = h :=
    fun h => dropVal_agg_one_lit_pd h tag 1 v0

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

  let fr3 := (({ fr with pc := some (code, 3) } : Frame).setLocal opt vAgg).setLocal dst (litVal v0)
  let s3 : State := { s with frames := fr3 :: rest }
  have hs3 : stepByteNoFuel bp s2 = .pure .op_project s3 := by
    have hget : (({ fr with pc := some (code, 3) } : Frame).setLocal opt vAgg).getLocal opt = some vAgg := by
      simp [Frame.getLocal, Frame.setLocal]
    simp only [stepByteNoFuel, stepNoFuel, s2, hm, stepCode, hfr2_pc, hins2, hfr2_adv,
               stepInstr, stepOp, stepProject, hget, List.getElem?_cons_zero, hdup_v,
               storeTop, s3, fr3, vAgg]
  have hnt3 : ¬ s3.isTerminal := by rintro ⟨_, hout⟩; simp [s3, hm] at hout
  have hfr3_pc : fr3.pc = some (code, 3) := rfl
  have hfr3_adv : { fr3 with pc := some (code, 4) } =
      (({ fr with pc := some (code, 4) } : Frame).setLocal opt vAgg).setLocal dst (litVal v0) := by
    cases fr; rfl

  let frFinal := ({ fr with pc := some (code, 4) } : Frame).setLocal dst (litVal v0)
  let sFinal : State := { s with frames := frFinal :: rest }
  have hs4 : stepByteNoFuel bp s3 = .pure .instr_drop sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s3, hm, stepCode, hfr3_pc, hins3, hfr3_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne, takeLocal_setLocal_self,
               Option.map_some, vAgg, hdrop_agg, sFinal, frFinal]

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

end Flick.Bytecode
