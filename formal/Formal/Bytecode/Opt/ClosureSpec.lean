import Formal.Bytecode.Opt.ClosureSpec.Step

/-!
# Closure Specialization Optimization Soundness (#981, Commit 2)

Proves bidirectional trace-and-outcome simulation (`specializeClosures_sim`) and
end-to-end composition with `#980` (`specializeClosures_translate_correct`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Bidirectional simulation for closure specialization (`#981` Commit 2). -/
theorem specializeClosures_sim (bp : BProgram) : PassSim bp (specializeClosures bp) := by
  by_cases hcan : canSpecializeClosures bp = true
  · let bp' := specializeClosures bp
    have hshell : bp'.shell = bp.shell := specializeClosures_shell bp
    have hpool : bp'.dictPool = bp.dictPool := specializeClosures_dictPool bp
    have hglob : bp'.globals = bp.globals := specializeClosures_globals bp
    have hdir : bp.directFunctions = [] := by
      unfold canSpecializeClosures at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1.2
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', specializeClosures, hcan, hdir]
    have h0 : ∀ c, ¬ IsClosureSpecMidPc bp c 0 := not_closureSpecMid_zero bp
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (IsClosureSpecMidPc bp) s)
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
          exact actionSafe_to_macroCase_cs hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_cs hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_cs hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_cs hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsClosureSpecMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_cs hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsClosureSpecMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsClosureSpecMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_cs hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsClosureSpecMidPc bp code pc := hfr_s code pc hpc
                  have hfn_map : bp'.getFunction code =
                      (bp.getFunction code).map (specializeClosureFn bp) :=
                    getFunction_specializeClosures hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      have hfn' : bp'.getFunction code = none := by rw [hfn_map, hfn]; rfl
                      exact actionSafe_to_macroCase_cs hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn, hfn', hdir, hdir'])
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                  BProgram.instrAt, hfn, hdir, State.halt]
                            exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                  | some bf =>
                      have hfn' : bp'.getFunction code = some (specializeClosureFn bp bf) := by
                        rw [hfn_map, hfn]; rfl
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsClosureSpecMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsClosureSpecMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ StateSafe (IsClosureSpecMidPc bp) x) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            exact actionSafe_to_macroCase_cs hnt
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins_eq, hins, hdir, hdir'])
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins, hdir, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have hpre := no_closureSpec_in_bp hcan hins
                            have heq_step : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_preClosureSpec_eq hshell hpool hglob s
                                { fr with pc := some (code, pc + 1) } rest hpre
                            have hsafe_step : ActionSafe (IsClosureSpecMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                h0 rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_cs hnt heq_step hsafe_step
                      cases hcand : closureSpecCandidate bp bf with
                      | none =>
                          have hnot_spec : ∀ p, ¬ IsClosureSpecMidPc bp code p := by
                            rintro p ⟨_, bf₀, c₀, hfn₀, hc₀⟩
                            rw [hfn] at hfn₀; injection hfn₀ with hEq; subst hEq
                            rw [hcand] at hc₀; nomatch hc₀
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn, hfn', specializeClosureFn, hcand])
                            (hnot_spec (pc + 1))
                            (fun _ _ t _ => hnot_spec t)
                      | some cand =>
                          obtain ⟨hbf_code, _, _, ha1, ha2, ha3, ha4⟩ :=
                            closureSpecCandidate_spec hcand
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact closureSpec_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc_ge5 : pc ≥ 5 := Classical.byContradiction fun hlt =>
                              hnot_mid ⟨by omega, bf, cand, hfn, hcand⟩
                            obtain ⟨k, rfl⟩ : ∃ k, pc = k + 5 := ⟨pc - 5, by omega⟩
                            have hins_eq : bp'.instrAt code (k + 5) = bp.instrAt code (k + 5) := by
                              simp [BProgram.instrAt, hfn, hfn', specializeClosureFn, hcand, hbf_code]
                            have hnx : ¬ IsClosureSpecMidPc bp code (k + 5 + 1) := by
                              rintro ⟨h14, _⟩; omega
                            have htg_all : ∀ i, bp.instrAt code (k + 5) = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsClosureSpecMidPc bp code t := by
                              intro i hins t ht ⟨ht14, _⟩
                              simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                              rcases ht14 with rfl | rfl | rfl | rfl
                              · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                              · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                              · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl
                              · exact codeAvoidsPc_getElem ha4 hins 4 ht rfl
                            exact oneStep hins_eq hnx htg_all
  · unfold specializeClosures
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `specializeClosures` (`#981` Commit 2). -/
theorem specializeClosures_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (specializeClosures bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte (specializeClosures bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (specializeClosures bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (specializeClosures bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (specializeClosures_sim bp) hm

end Flick.Bytecode
