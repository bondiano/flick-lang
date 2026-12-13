import Formal.Bytecode.Opt.TryUnitArm.TryFuseMacro

/-!
# Simulation Proof for `fuseTryCalls` (`#981`, Commit 6 Part A)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem fuseTryCalls_sim (bp : BProgram) : PassSim bp (fuseTryCalls bp) := by
  by_cases hcan : canFuseTryCalls bp = true
  · let bp' := fuseTryCalls bp
    have hshell : bp'.shell = bp.shell := fuseTryCalls_shell bp
    have hdir : bp.directFunctions = [] := by
      unfold canFuseTryCalls at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1.2
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', fuseTryCalls, hcan, hdir]
    have h0 : ∀ c, ¬ IsTryFuseMidPc bp c 0 := not_tryFuseMid_zero bp
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (IsTryFuseMidPc bp) s)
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
          exact actionSafe_to_macroCase_tf hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_tf hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_tf hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_tf hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsTryFuseMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_tf hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsTryFuseMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsTryFuseMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_tf hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsTryFuseMidPc bp code pc := hfr_s code pc hpc
                  have hfn' : bp'.getFunction code =
                      (bp.getFunction code).map (fuseTryCallsFn bp) :=
                    getFunction_fuseTryCalls hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      exact actionSafe_to_macroCase_tf hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn', hfn, hdir, hdir'])
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn, hdir, State.halt]
                            exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                  | some bf =>
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsTryFuseMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsTryFuseMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ StateSafe (IsTryFuseMidPc bp) x) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            exact actionSafe_to_macroCase_tf hnt
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins_eq, hins, hdir, hdir'])
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins, hdir, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have hpre := no_tryCall_in_bp hcan hins
                            have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_preTryFuse_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest hpre
                            have hsafe : ActionSafe (IsTryFuseMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) })
                                (rest := rest) h0 rfl hnx (htg_all instr hins)
                                (hfr ▸ hs.frames) hrest_s hs.mode hs.conts hs.fibers
                            exact actionSafe_to_macroCase_tf hnt hstep_eq hsafe
                      have htg_of_get : ∀ i, bf.code[pc]? = some i →
                          ∀ t ∈ i.jumpTargets, ¬ IsTryFuseMidPc bp code t := by
                        intro i hget t ht ⟨⟨ht1, ht5⟩, bf2, cand2, hfn2, hcand2⟩
                        rw [hfn] at hfn2; injection hfn2 with hbf_eq; subst hbf_eq
                        obtain ⟨_, _, _, _, _, _, ha1, ha2, ha3, ha4, ha5⟩ :=
                          tryCallCandidate_spec hcand2
                        have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
                        rcases hcases with rfl | rfl | rfl | rfl | rfl
                        · exact codeAvoidsPc_getElem ha1 hget 1 ht rfl
                        · exact codeAvoidsPc_getElem ha2 hget 2 ht rfl
                        · exact codeAvoidsPc_getElem ha3 hget 3 ht rfl
                        · exact codeAvoidsPc_getElem ha4 hget 4 ht rfl
                        · exact codeAvoidsPc_getElem ha5 hget 5 ht rfl
                      cases hcand : tryCallCandidate bp bf with
                      | none =>
                          refine oneStep ?_ ?_ ?_
                          · simp [BProgram.instrAt, hfn', hfn, fuseTryCallsFn, hcand]
                          · rintro ⟨_, bf2, cand2, hfn2, hcand2⟩
                            rw [hfn] at hfn2; injection hfn2 with hbf_eq; subst hbf_eq
                            rw [hcand] at hcand2; cases hcand2
                          · intro i hins; simp [BProgram.instrAt, hfn] at hins
                            exact htg_of_get i hins
                      | some cand =>
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact tryCall_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc6 : 6 ≤ pc :=
                              Nat.le_of_not_lt fun hlt =>
                                hnot_mid ⟨⟨by omega, by omega⟩, bf, cand, hfn, hcand⟩
                            refine oneStep ?_ ?_ ?_
                            · simp [BProgram.instrAt, hfn', hfn, fuseTryCallsFn_of_pc_ge_6 bp bf hpc6]
                            · rintro ⟨⟨_, hle⟩, _⟩; omega
                            · intro i hins; simp [BProgram.instrAt, hfn] at hins
                              exact htg_of_get i hins
  · have hnoop : fuseTryCalls bp = bp := by simp [fuseTryCalls, hcan]
    rw [hnoop]; exact PassSim.refl bp

end Flick.Bytecode
