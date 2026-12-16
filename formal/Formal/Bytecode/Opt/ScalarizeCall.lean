import Formal.Bytecode.Opt.ScalarizeCall.Macro

/-!
# Scalarized Aggregate Calling-Convention Soundness (`#1819`)

Proves bidirectional trace-and-outcome simulation (`scalarizeCall_sim`) and
end-to-end composition with `#980` (`scalarizeCall_translate_correct`) for
`optimizeScalarizeCalls` (synthesizing a fresh multi-return direct entry point
with `BInstr.returnMulti` and rewriting call sites to multi-destination
`BInstr.callDirect` with `Dest.bindMulti`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Bidirectional simulation for scalarized aggregate arguments and multi-register
returns (`#1819`). -/
theorem scalarizeCall_sim (bp : BProgram) : PassSim bp (optimizeScalarizeCalls bp) := by
  by_cases hcan : canScalarizeCalls bp = true
  · let bp' := optimizeScalarizeCalls bp
    let scalCode := freshDirectCodeId bp
    have hshell : bp'.shell = bp.shell := optimizeScalarizeCalls_shell bp
    have hdir : bp.directFunctions = [] := by
      unfold canScalarizeCalls at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1.2
    have h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ BadScalarize bp c 0 :=
      fun c hc => not_badScalarize_zero c hc
    have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ BadScalarize bp c 0 := by
      intro c hc; simp [BProgram.getDirectFunction, hdir] at hc
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (BadScalarize bp) s)
    · intro s code args b hb
      refine ⟨b, ?_, rfl, StateSafe.with_fuel 0 (start_safe_in h0 hb)⟩
      rw [hshell]; exact hb
    · rintro s b ⟨rfl, _⟩; rfl
    · rintro s b o ⟨rfl, _⟩ hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
    · rintro s b o' ⟨rfl, _⟩ hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
    · rintro s b ⟨rfl, _⟩; exact Iff.rfl
    · rintro s b ⟨rfl, hs⟩ hnt
      have hnr := stepNonRunning_safe_in (bp := bp) h0 hs
      cases hm : s.mode with
      | halted out => exact False.elim (hnt ⟨out, hm⟩)
      | unwinding cause =>
          exact actionSafe_to_macroCase_sc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_sc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_sc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_sc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (BadScalarize bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_sc hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (BadScalarize bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (BadScalarize bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_sc hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_bad : ¬ BadScalarize bp code pc := hfr_s code pc hpc
                  have hnot_mid : ¬ IsScalarizeMidPc bp code pc := fun h => hnot_bad (.inl h)
                  have hfn' : bp'.getFunction code =
                      (bp.getFunction code).map (optimizeScalarizeFn bp scalCode) :=
                    getFunction_optimizeScalarizeCalls hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      exact False.elim (hnot_bad (.inr (by simp [hfn])))
                  | some bf =>
                      have hne_scal : code ≠ scalCode := by
                        intro heq
                        rw [heq, getFunction_freshDirectCodeId_none bp] at hfn
                        nomatch hfn
                      have hdir'_code : bp'.directInstrAt code pc = none := by
                        simp [bp', BProgram.directInstrAt,
                              getDirectFunction_optimizeScalarizeCalls_ne hcan hne_scal]
                      have hnot_none : ¬ (bp.getFunction code).isNone = true := by
                        simp [hfn]
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx_mid : ¬ IsScalarizeMidPc bp code (pc + 1))
                          (htg_mid : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsScalarizeMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ StateSafe (BadScalarize bp) x) s s := by
                        have hnx : ¬ BadScalarize bp code (pc + 1) := by
                          rintro (h | h); exact hnx_mid h; exact hnot_none h
                        have htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ BadScalarize bp code t := by
                          intro i hins t ht
                          rintro (h | h); exact htg_mid i hins t ht h; exact hnot_none h
                        cases hins : bp.instrAt code pc with
                        | none =>
                            exact actionSafe_to_macroCase_sc hnt
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins_eq, hins, hdir, hdir'_code])
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins, hdir, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have hpre := no_scalarize_in_bp hcan hins
                            have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_preScalarize_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest hpre
                            have hsafe : ActionSafe (BadScalarize bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe_in (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) })
                                (rest := rest) h0 h0dir rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_sc hnt hstep_eq hsafe
                      have htg_of_cand {cand : ScalarizeCand}
                          (hcand2 : scalarizeCandidate bp bf = some cand) :
                          ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsScalarizeMidPc bp code t := by
                        obtain ⟨_, _, _, _, ha1, ha2, ha3, ha4, ha5⟩ :=
                          scalarizeCandidate_spec hcand2
                        intro i hins t ht ⟨h15, _⟩
                        simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                        rcases h15 with rfl | rfl | rfl | rfl | rfl
                        · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                        · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                        · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl
                        · exact codeAvoidsPc_getElem ha4 hins 4 ht rfl
                        · exact codeAvoidsPc_getElem ha5 hins 5 ht rfl
                      cases hcand : scalarizeCandidate bp bf with
                      | none =>
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn', hfn, optimizeScalarizeFn, hcand])
                            (by rintro ⟨_, bf', c', hfn2, hc2⟩
                                rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                rw [hcand] at hc2; nomatch hc2)
                            (by intro i _ t _ ⟨_, bf', c', hfn2, hc2⟩
                                rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                rw [hcand] at hc2; nomatch hc2)
                      | some cand =>
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact scalarizeCall_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc6 : 6 ≤ pc := Classical.byContradiction fun hlt =>
                              hnot_mid ⟨by omega, bf, cand, hfn, hcand⟩
                            exact oneStep
                              (by simp [BProgram.instrAt, hfn', hfn,
                                        optimizeScalarizeFn_of_pc_ge_6 bp scalCode bf hpc6])
                              (by rintro ⟨h15, _⟩; omega)
                              (htg_of_cand hcand)
  · unfold optimizeScalarizeCalls
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeScalarizeCalls` (`#1819`). -/
theorem scalarizeCall_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeScalarizeCalls bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeScalarizeCalls bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeScalarizeCalls bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeScalarizeCalls bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (scalarizeCall_sim bp) hm

end Flick.Bytecode
