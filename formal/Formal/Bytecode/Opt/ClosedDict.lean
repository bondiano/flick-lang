import Formal.Bytecode.Opt.ClosedDict.Defs

/-!
# Closed Dictionary Pooling Optimization Soundness (#981, Commit 1)

Proves bidirectional trace-and-outcome simulation (`poolClosedDicts_sim`) and
end-to-end composition with `#980` (`poolClosedDicts_translate_correct`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Bidirectional simulation for closed-dictionary pooling (`#981` Commit 1). -/
theorem poolClosedDicts_sim (bp : BProgram) : PassSim bp (poolClosedDicts bp) := by
  by_cases hcan : canPoolClosedDicts bp = true
  · let bp' := poolClosedDicts bp
    have hshell : bp'.shell = bp.shell := poolClosedDicts_shell bp
    have hnd : (bp.functions.map Prod.fst).Nodup := by
      unfold canPoolClosedDicts at hcan
      simp only [Bool.and_eq_true] at hcan
      exact nodupB_iff.mp hcan.1.1.1
    have hdir : bp.directFunctions = [] := by
      unfold canPoolClosedDicts at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1.2
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', poolClosedDicts, hcan, hdir]
    have hbp'_eq : bp' =
        let (fns', pool') := poolClosedDictsGo bp.functions bp.dictPool
        { bp with functions := fns', dictPool := pool' } := by
      simp [bp', poolClosedDicts, hcan]
    have hspec := (poolGo_spec bp.functions bp.dictPool).2 hnd
    have h0 : ∀ c, ¬ IsPooledMidPc bp c 0 := not_pooledMid_zero bp
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (IsPooledMidPc bp) s)
    · intro s code args b hb
      refine ⟨b, ?_, rfl, StateSafe.with_fuel 0 (start_safe h0 hb)⟩
      rw [hshell]; exact hb
    · rintro s b ⟨rfl, _⟩; rfl
    · rintro s b o ⟨rfl, _⟩ hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
    · rintro s b o' ⟨rfl, _⟩ hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
    · rintro s b ⟨rfl, _⟩; exact Iff.rfl
    · rintro s b ⟨rfl, hs⟩ hnt
      have hnr := stepNonRunning_safe (bp := bp) h0 hs
      cases hm : s.mode with
      | halted out => exact False.elim (hnt ⟨out, hm⟩)
      | unwinding cause =>
          exact actionSafe_to_macroCase hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsPooledMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsPooledMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsPooledMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsPooledMidPc bp code pc := hfr_s code pc hpc
                  have hsc := hspec code
                  have hget_bp : (bp.functions.find? fun p => p.1 == code).map Prod.snd =
                      bp.getFunction code := rfl
                  have hget_bp' :
                      ((poolClosedDictsGo bp.functions bp.dictPool).1.find? fun p => p.1 == code).map Prod.snd =
                      bp'.getFunction code := by
                    rw [hbp'_eq]; rfl
                  rw [hget_bp, hget_bp'] at hsc
                  cases hfn : bp.getFunction code with
                  | none =>
                      rw [hfn] at hsc
                      cases hfn' : bp'.getFunction code with
                      | some _ => rw [hfn'] at hsc; exact False.elim hsc
                      | none =>
                          exact actionSafe_to_macroCase hnt
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hfn', hdir, hdir'])
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hdir, State.halt]
                                exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                  | some bf =>
                      rw [hfn] at hsc
                      cases hfn' : bp'.getFunction code with
                      | none => rw [hfn'] at hsc; exact False.elim hsc
                      | some bf' =>
                          rw [hfn'] at hsc
                          have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                              (hnx : ¬ IsPooledMidPc bp code (pc + 1))
                              (htg_all : ∀ i, bp.instrAt code pc = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsPooledMidPc bp code t) :
                              MacroCase bp bp'
                                (fun x y => x = y ∧ StateSafe (IsPooledMidPc bp) x) s s := by
                            cases hins : bp.instrAt code pc with
                            | none =>
                                exact actionSafe_to_macroCase hnt
                                  (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                            hins_eq, hins, hdir, hdir'])
                                  (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                            hins, hdir, State.halt]
                                      exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                            | some instr =>
                                have hnp := no_loadPool_in_bp hcan hins
                                have heq_step : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                                  simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins_eq, hins]
                                  exact stepInstr_nonPool_eq hshell s
                                    { fr with pc := some (code, pc + 1) } rest hnp
                                have hsafe_step : ActionSafe (IsPooledMidPc bp) (stepByteNoFuel bp s) := by
                                  simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                                  exact stepInstr_safe (bp := bp) (s := s)
                                    (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                    h0 rfl hnx (htg_all instr hins)
                                    hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                                exact actionSafe_to_macroCase hnt heq_step hsafe_step
                          rcases hsc with ⟨rfl, hcand_none⟩ | ⟨tmp, v, dst, lbl, isG, restCode, pre, ext,
                                                                hcand_some, hbf'_eq, hpool_eq⟩
                          · -- Unpooled function `bf = bf'`: `poolCandidate bf = none`
                            have hnot_pooled : ∀ p, ¬ IsPooledMidPc bp code p := by
                              rintro p ⟨_, bf₀, cand, hfn₀, hc₀⟩
                              rw [hfn] at hfn₀; injection hfn₀ with hEq; subst hEq
                              rw [hcand_none] at hc₀; nomatch hc₀
                            exact oneStep
                              (by simp [BProgram.instrAt, hfn, hfn'])
                              (hnot_pooled (pc + 1))
                              (fun _ _ t _ => hnot_pooled t)
                          · -- Pooled function at `code`
                            obtain ⟨hbf_code, havoid⟩ := poolCandidate_spec hcand_some
                            by_cases hpc0 : pc = 0
                            · -- `pc = 0`: 2 pure steps in `bp` match 1 pure `.loadPool` step in `bp'`
                              subst hpc0
                              have hpool_bp' : bp'.dictPool =
                                  pre ++ [⟨.dictionary [(lbl, isG, .imm v)], []⟩] ++ ext := by
                                rw [hbp'_eq]; exact hpool_eq
                              have hins_bp0 : bp.instrAt code 0 = some (.literal tmp v) := by
                                simp [BProgram.instrAt, hfn, hbf_code]
                              have hins_bp'0 : bp'.instrAt code 0 =
                                  some (.loadPool dst pre.length 2) := by
                                simp [BProgram.instrAt, hfn', hbf'_eq]
                              let fr1 := ({ fr with pc := some (code, 1) } : Frame).setLocal tmp (litVal v)
                              let s_mid : State := { s with frames := fr1 :: rest }
                              have hs1 : stepByteNoFuel bp s = .pure .op_literal s_mid := by
                                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                           hins_bp0, stepInstr, stepOp, storeTop, s_mid, fr1]
                                cases v <;> (cases s; dsimp only at hm; subst hm; rfl)
                              have hnt_mid : ¬ s_mid.isTerminal := by
                                rintro ⟨out, hout⟩
                                simp [s_mid, hm] at hout
                              have hfr1_pc : fr1.pc = some (code, 1) := rfl
                              have hins_bp1 : bp.instrAt code 1 =
                                  some (.dictionary dst [(lbl, tmp, isG)]) := by
                                simp [BProgram.instrAt, hfn, hbf_code]
                              have hfr1_adv : { fr1 with pc := some (code, 2) } =
                                  ({ fr with pc := some (code, 2) } : Frame).setLocal tmp (litVal v) := by
                                cases fr; rfl
                              let allocRes := s.heap.alloc (.dict [(lbl, isG, litVal v)])
                              let s_after : State :=
                                { s with heap := allocRes.1,
                                         frames := ({ fr with pc := some (code, 2) } : Frame).setLocal dst allocRes.2 :: rest }
                              have hs2 : stepByteNoFuel bp s_mid = .pure .op_dictionary s_after := by
                                simp only [stepByteNoFuel, stepNoFuel, s_mid, hm, stepCode, hfr1_pc,
                                           hins_bp1, hfr1_adv, stepInstr, List.map,
                                           stepOp, DictEntry.ofSlot_local,
                                           takeLocals, takeLocal_setLocal_self, List.zip,
                                           List.zipWith, storeTop, s_after, allocRes]
                                cases isG <;> (cases s; dsimp only at hm; subst hm; rfl)
                              have hs_bp' : stepByteNoFuel bp' s = .pure .op_dictionary s_after := by
                                have hget_entry : bp'.dictPool[pre.length]? =
                                    some ⟨.dictionary [(lbl, isG, .imm v)], []⟩ := by
                                  rw [hpool_bp']; simp [List.append_assoc]
                                have heval : evalPoolNode (bp'.dictPool.length + 1) bp'.dictPool s.heap pre.length =
                                    some allocRes := by
                                  rw [hpool_bp']
                                  exact evalPoolNode_singleton_imm pre ext s.heap lbl isG v
                                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                           hins_bp'0, stepInstr, stepFused, stepOpt, hget_entry,
                                           poolGuardsOk, List.all_nil, Bool.and_self, ↓reduceIte,
                                           heval, jump, Option.map_some, storeTop, s_after]
                              have hsafe_after : StateSafe (IsPooledMidPc bp) s_after := by
                                refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
                                intro g hg
                                simp only [s_after, List.mem_cons] at hg
                                rcases hg with rfl | hg
                                · intro c₂ pc₂ hpc₂ ⟨hpc₂_1, _⟩
                                  simp [Frame.setLocal] at hpc₂
                                  omega
                                · exact hrest_s g hg
                              exact .pure
                                (.succ hnt hs1 (.succ hnt_mid hs2 (.zero s_after)))
                                (.succ hnt hs_bp' (.zero s_after))
                                ⟨rfl, hsafe_after⟩
                            · -- `pc ≠ 0` (and `pc ≠ 1` by `hnot_mid`), so `pc ≥ 2`
                              have hpc_ne1 : pc ≠ 1 := fun h1 =>
                                hnot_mid ⟨h1, bf, (tmp, v, dst, lbl, isG, restCode), hfn, hcand_some⟩
                              obtain ⟨k, rfl⟩ : ∃ k, pc = k + 2 := ⟨pc - 2, by omega⟩
                              have hins_eq : bp'.instrAt code (k + 2) = bp.instrAt code (k + 2) := by
                                simp [BProgram.instrAt, hfn, hfn', hbf_code, hbf'_eq]
                              have hnx : ¬ IsPooledMidPc bp code (k + 2 + 1) := by
                                rintro ⟨h1, _⟩; omega
                              have htg_all : ∀ i, bp.instrAt code (k + 2) = some i →
                                  ∀ t ∈ i.jumpTargets, ¬ IsPooledMidPc bp code t := by
                                intro i hins t ht ⟨ht1, _⟩
                                simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                                exact codeAvoidsPc_getElem havoid hins t ht ht1
                              exact oneStep hins_eq hnx htg_all
  · unfold poolClosedDicts
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `poolClosedDicts` (`#981` Commit 1). -/
theorem poolClosedDicts_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (poolClosedDicts bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte (poolClosedDicts bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (poolClosedDicts bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (poolClosedDicts bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (poolClosedDicts_sim bp) hm

end Flick.Bytecode
