import Formal.Bytecode.Opt.DirectCall.Macro

/-!
# Direct Multi-Argument Call & Tail-Call Lowering Soundness (`#1819`)

Proves bidirectional trace-and-outcome simulation (`directCall_sim`) and
end-to-end composition with `#980` (`directCall_translate_correct`) for
`optimizeDirectCalls` (`BInstr.callDirect` and `BInstr.tailCallDirect`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem actionSafe_to_macroCase_dc {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsDirectCallMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsDirectCallMidPc bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

/-- Bidirectional simulation for direct multi-argument calls and in-place tail
calls (`#1819`). -/
theorem directCall_sim (bp : BProgram) : PassSim bp (optimizeDirectCalls bp) := by
  by_cases hcan : canOptimizeDirectCalls bp = true
  · let bp' := optimizeDirectCalls bp
    have hshell : bp'.shell = bp.shell := optimizeDirectCalls_shell bp
    have hdir : bp.directFunctions = [] := by
      unfold canOptimizeDirectCalls at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1.2
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', optimizeDirectCalls, hcan, hdir]
    have h0 : ∀ c, ¬ IsDirectCallMidPc bp c 0 := not_directCallMid_zero bp
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (IsDirectCallMidPc bp) s)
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
          exact actionSafe_to_macroCase_dc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_dc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_dc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_dc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsDirectCallMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_dc hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsDirectCallMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsDirectCallMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_dc hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsDirectCallMidPc bp code pc := hfr_s code pc hpc
                  have hfn' : bp'.getFunction code =
                      (bp.getFunction code).map (optimizeDirectCallFn bp) :=
                    getFunction_optimizeDirectCalls hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      exact actionSafe_to_macroCase_dc hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn', hfn, hdir, hdir'])
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn, hdir, State.halt]
                            exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                  | some bf =>
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsDirectCallMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsDirectCallMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ StateSafe (IsDirectCallMidPc bp) x) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            exact actionSafe_to_macroCase_dc hnt
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins_eq, hins, hdir, hdir'])
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins, hdir, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have hpre := no_directCall_in_bp hcan hins
                            have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_preDirectCall_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest hpre
                            have hsafe : ActionSafe (IsDirectCallMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) })
                                (rest := rest) h0 rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_dc hnt hstep_eq hsafe
                      have htg_of_cand {cand : DirectCallCand}
                          (hcand2 : directCallCandidate bp bf = some cand) :
                          ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsDirectCallMidPc bp code t := by
                        obtain ⟨_, _, _, _, _, _, ha1, ha2, ha3, ha4, ha5, ha6⟩ :=
                          directCallCandidate_spec hcand2
                        intro i hins t ht ⟨h16, _⟩
                        simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                        rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                        · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                        · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl
                        · exact codeAvoidsPc_getElem ha4 hins 4 ht rfl
                        · exact codeAvoidsPc_getElem ha5 hins 5 ht rfl
                        · exact codeAvoidsPc_getElem ha6 hins 6 ht rfl
                      cases hcand : directCallCandidate bp bf with
                      | none =>
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn', hfn, optimizeDirectCallFn, hcand])
                            (by rintro ⟨_, bf', c', hfn2, hc2⟩
                                rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                rw [hcand] at hc2; nomatch hc2)
                            (by intro i _ t _ ⟨_, bf', c', hfn2, hc2⟩
                                rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                rw [hcand] at hc2; nomatch hc2)
                      | some cand =>
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact directCall_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc7 : 7 ≤ pc := Classical.byContradiction fun hlt =>
                              hnot_mid ⟨by omega, bf, cand, hfn, hcand⟩
                            exact oneStep
                              (by simp [BProgram.instrAt, hfn', hfn, optimizeDirectCallFn_of_pc_ge_7 bp bf hpc7])
                              (by rintro ⟨h16, _⟩; omega)
                              (htg_of_cand hcand)
  · unfold optimizeDirectCalls
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeDirectCalls` (`#1819`). -/
theorem directCall_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeDirectCalls bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeDirectCalls bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeDirectCalls bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeDirectCalls bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (directCall_sim bp) hm

end Flick.Bytecode
