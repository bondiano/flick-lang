import Formal.Bytecode.Opt.SwitchTag.Step

/-!
# Multi-Way Tagged Constructor Switch Soundness (`#2250`)

Proves bidirectional trace-and-outcome simulation (`switchTag_sim`) and
end-to-end composition with `#980` (`switchTag_translate_correct`) for
`optimizeSwitchTag`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem stepDirect_none_midPc_st {bp : BProgram} {code : CodeId}
    (hfn : bp.getFunction code = none) (p : Nat) :
    ¬ IsSwitchTagMidPc bp code p := by
  rintro ⟨_, bf₀, _, hfn₀, _⟩
  rw [hfn] at hfn₀; nomatch hfn₀

/-- Bidirectional simulation for multi-way tagged constructor switch folding (`#2250`). -/
theorem switchTag_sim (bp : BProgram) : PassSim bp (optimizeSwitchTag bp) := by
  by_cases hcan : canOptimizeSwitchTag bp = true
  · let bp' := optimizeSwitchTag bp
    have hshell : bp'.shell = bp.shell := optimizeSwitchTag_shell bp
    have hdir_fn : ∀ c, bp'.getDirectFunction c = bp.getDirectFunction c :=
      getDirectFunction_optimizeSwitchTag bp
    have h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ IsSwitchTagMidPc bp c 0 :=
      fun c _ => not_switchTagMid_zero bp c
    have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ IsSwitchTagMidPc bp c 0 :=
      fun c _ => not_switchTagMid_zero bp c
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ (s.isTerminal ∨ StateSafe (IsSwitchTagMidPc bp) s))
    · intro s code args b hb
      refine ⟨b, ?_, rfl, Or.inr (StateSafe.with_fuel 0 (start_safe_in h0 hb))⟩
      rw [hshell]; exact hb
    · rintro s b ⟨rfl, _⟩; rfl
    · rintro s b o ⟨rfl, _⟩ hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
    · rintro s b o' ⟨rfl, _⟩ hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
    · rintro s b ⟨rfl, _⟩; exact Iff.rfl
    · rintro s b ⟨rfl, hs⟩ hnt
      rcases hs with hterm | hs
      · exact False.elim (hnt hterm)
      have hnr := stepNonRunning_safe_in (bp := bp) h0 hs
      cases hm : s.mode with
      | halted out => exact False.elim (hnt ⟨out, hm⟩)
      | unwinding cause =>
          exact actionSafe_to_macroCase_st hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_st hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_st hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_st hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsSwitchTagMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_st hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsSwitchTagMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsSwitchTagMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_st hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsSwitchTagMidPc bp code pc := hfr_s code pc hpc
                  have hfn_map : bp'.getFunction code =
                      (bp.getFunction code).map optimizeSwitchTagFn :=
                    getFunction_optimizeSwitchTag hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      have hfn' : bp'.getFunction code = none := by rw [hfn_map, hfn]; rfl
                      have hdir_at : bp'.directInstrAt code pc = bp.directInstrAt code pc := by
                        simp [BProgram.directInstrAt, hdir_fn]
                      cases hd : bp.directInstrAt code pc with
                      | none =>
                          exact actionSafe_to_macroCase_st hnt
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hfn', hdir_at, hd])
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hd, State.halt]
                                exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                      | some instr =>
                          have hnx := stepDirect_none_midPc_st hfn (pc + 1)
                          have htg : ∀ t ∈ instr.jumpTargets, ¬ IsSwitchTagMidPc bp code t :=
                            fun t _ => stepDirect_none_midPc_st hfn t
                          have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hfn', hdir_at, hd, Option.bind_none]
                            exact stepInstr_optimizeSwitchTag_eq hcan s
                              { fr with pc := some (code, pc + 1) } rest instr
                          have hsafe : ActionSafe (IsSwitchTagMidPc bp) (stepByteNoFuel bp s) := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hd, Option.bind_none]
                            exact stepInstr_safe_in (bp := bp) (s := s)
                              (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                              h0 h0dir rfl hnx htg
                              hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                          exact actionSafe_to_macroCase_st hnt hstep_eq hsafe
                  | some bf =>
                      have hfn' : bp'.getFunction code = some (optimizeSwitchTagFn bf) := by
                        rw [hfn_map, hfn]; rfl
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsSwitchTagMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsSwitchTagMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsSwitchTagMidPc bp) x)) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            have hd : bp.directInstrAt code pc = none :=
                              directInstrAt_none_of_getFunction_st hcan hfn pc
                            have hd' : bp'.directInstrAt code pc = none := by
                              unfold BProgram.directInstrAt; rw [hdir_fn]; exact hd
                            exact actionSafe_to_macroCase_st hnt
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins_eq, hins, hd, hd'])
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins, hd, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have heq_step : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_optimizeSwitchTag_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest instr
                            have hsafe_step : ActionSafe (IsSwitchTagMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe_in (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                h0 h0dir rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_st hnt heq_step hsafe_step
                      cases hcand : switchTagCandidate bf with
                      | none =>
                          have hnot_st : ∀ p, ¬ IsSwitchTagMidPc bp code p := by
                            rintro p ⟨_, bf₀, c₀, hfn₀, hc₀⟩
                            rw [hfn] at hfn₀; injection hfn₀ with hEq; subst hEq
                            rw [hcand] at hc₀; nomatch hc₀
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn, hfn', optimizeSwitchTagFn, hcand])
                            (hnot_st (pc + 1))
                            (fun _ _ t _ => hnot_st t)
                      | some cand =>
                          obtain ⟨hcode, _, _, _, ha1⟩ := switchTagCandidate_spec hcand
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact switchTag_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc_ge2 : pc ≥ 2 := Classical.byContradiction fun hlt =>
                              hnot_mid ⟨by omega, bf, cand, hfn, hcand⟩
                            obtain ⟨k, rfl⟩ : ∃ k, pc = k + 2 := ⟨pc - 2, by omega⟩
                            have hins_eq : bp'.instrAt code (k + 2) = bp.instrAt code (k + 2) := by
                              simp [BProgram.instrAt, hfn, hfn', optimizeSwitchTagFn, hcand, hcode]
                            have hnx : ¬ IsSwitchTagMidPc bp code (k + 2 + 1) := by
                              rintro ⟨h1, _⟩; omega
                            have htg_all : ∀ i, bp.instrAt code (k + 2) = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsSwitchTagMidPc bp code t := by
                              intro i hins t ht ⟨ht1, _⟩
                              have hrest_get : cand.rest[k]? = some i := by
                                simpa [BProgram.instrAt, hfn, hcode] using hins
                              exact codeAvoidsPc_getElem ha1 hrest_get t ht ht1
                            exact oneStep hins_eq hnx htg_all
  · unfold optimizeSwitchTag
    rw [ite_eq_right (fun h => (hcan h).elim)]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeSwitchTag` (`#2250`). -/
theorem switchTag_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeSwitchTag bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte (optimizeSwitchTag bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeSwitchTag bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeSwitchTag bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (switchTag_sim bp) hm

end Flick.Bytecode
