import Formal.Bytecode.Opt.CharCodeAt.Step

/-!
# Fused `String.char_code_at` + `Option` Match Soundness (`#2111`)

Proves bidirectional trace-and-outcome simulation (`charCodeAt_sim`) and
end-to-end composition with `#980` (`charCodeAt_translate_correct`) for
`optimizeCharCodeAt`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem stepDirect_none_midPc_cc {bp : BProgram} {code : CodeId}
    (hfn : bp.getFunction code = none) (p : Nat) :
    ¬ IsCharCodeAtMidPc bp code p := by
  rintro ⟨_, bf₀, _, hfn₀, _⟩
  rw [hfn] at hfn₀; nomatch hfn₀

/-- Bidirectional simulation for fused `String.char_code_at` + `Option` match rewriting (`#2111`). -/
theorem charCodeAt_sim (bp : BProgram) : PassSim bp (optimizeCharCodeAt bp) := by
  by_cases hcan : canOptimizeCharCodeAt bp = true
  · let bp' := optimizeCharCodeAt bp
    have hshell : bp'.shell = bp.shell := optimizeCharCodeAt_shell bp
    have hdir_fn : ∀ c, bp'.getDirectFunction c = bp.getDirectFunction c :=
      getDirectFunction_optimizeCharCodeAt bp
    have h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ IsCharCodeAtMidPc bp c 0 :=
      fun c _ => not_charCodeAtMid_zero bp c
    have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ IsCharCodeAtMidPc bp c 0 :=
      fun c _ => not_charCodeAtMid_zero bp c
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ (s.isTerminal ∨ StateSafe (IsCharCodeAtMidPc bp) s))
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
          exact actionSafe_to_macroCase_cc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_cc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_cc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_cc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsCharCodeAtMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_cc hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsCharCodeAtMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsCharCodeAtMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_cc hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsCharCodeAtMidPc bp code pc := hfr_s code pc hpc
                  have hfn_map : bp'.getFunction code =
                      (bp.getFunction code).map optimizeCharCodeAtFn :=
                    getFunction_optimizeCharCodeAt hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      have hfn' : bp'.getFunction code = none := by rw [hfn_map, hfn]; rfl
                      have hdir_at : bp'.directInstrAt code pc = bp.directInstrAt code pc := by
                        simp [BProgram.directInstrAt, hdir_fn]
                      cases hd : bp.directInstrAt code pc with
                      | none =>
                          exact actionSafe_to_macroCase_cc hnt
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hfn', hdir_at, hd])
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hd, State.halt]
                                exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                      | some instr =>
                          have hnx := stepDirect_none_midPc_cc hfn (pc + 1)
                          have htg : ∀ t ∈ instr.jumpTargets, ¬ IsCharCodeAtMidPc bp code t :=
                            fun t _ => stepDirect_none_midPc_cc hfn t
                          have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hfn', hdir_at, hd, Option.bind_none]
                            exact stepInstr_optimizeCharCodeAt_eq hcan s
                              { fr with pc := some (code, pc + 1) } rest instr
                          have hsafe : ActionSafe (IsCharCodeAtMidPc bp) (stepByteNoFuel bp s) := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hd, Option.bind_none]
                            exact stepInstr_safe_in (bp := bp) (s := s)
                              (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                              h0 h0dir rfl hnx htg
                              hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                          exact actionSafe_to_macroCase_cc hnt hstep_eq hsafe
                  | some bf =>
                      have hfn' : bp'.getFunction code = some (optimizeCharCodeAtFn bf) := by
                        rw [hfn_map, hfn]; rfl
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsCharCodeAtMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsCharCodeAtMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsCharCodeAtMidPc bp) x)) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            have hd : bp.directInstrAt code pc = none :=
                              directInstrAt_none_of_getFunction_cc hcan hfn pc
                            have hd' : bp'.directInstrAt code pc = none := by
                              unfold BProgram.directInstrAt; rw [hdir_fn]; exact hd
                            exact actionSafe_to_macroCase_cc hnt
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins_eq, hins, hd, hd'])
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins, hd, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have heq_step : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_optimizeCharCodeAt_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest instr
                            have hsafe_step : ActionSafe (IsCharCodeAtMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe_in (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                h0 h0dir rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_cc hnt heq_step hsafe_step
                      cases hcand : charCodeAtCandidate bf with
                      | none =>
                          have hnot_cc : ∀ p, ¬ IsCharCodeAtMidPc bp code p := by
                            rintro p ⟨_, bf₀, c₀, hfn₀, hc₀⟩
                            rw [hfn] at hfn₀; injection hfn₀ with hEq; subst hEq
                            rw [hcand] at hc₀; nomatch hc₀
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn, hfn', optimizeCharCodeAtFn, hcand])
                            (hnot_cc (pc + 1))
                            (fun _ _ t _ => hnot_cc t)
                      | some cand =>
                          obtain ⟨hcases, ha1, ha2, ha3, ha4⟩ := charCodeAtCandidate_spec hcand
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact charCodeAt_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hpc_ge5 : pc ≥ 5 := Classical.byContradiction fun hlt =>
                              hnot_mid ⟨⟨by omega, by omega⟩, bf, cand, hfn, hcand⟩
                            obtain ⟨k, rfl⟩ : ∃ k, pc = k + 5 := ⟨pc - 5, by omega⟩
                            have hins_eq : bp'.instrAt code (k + 5) = bp.instrAt code (k + 5) := by
                              rcases hcases with ⟨hd, hcode⟩ | ⟨v, hd, hcode⟩ <;>
                                simp [BProgram.instrAt, hfn, hfn', optimizeCharCodeAtFn, hcand,
                                      hd, hcode]
                            have hnx : ¬ IsCharCodeAtMidPc bp code (k + 5 + 1) := by
                              rintro ⟨⟨_, h14⟩, _⟩; omega
                            have htg_all : ∀ i, bp.instrAt code (k + 5) = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsCharCodeAtMidPc bp code t := by
                              intro i hins t ht ⟨⟨ht1, ht4⟩, _⟩
                              have hrest_get : cand.rest[k]? = some i := by
                                rcases hcases with ⟨_, hcode⟩ | ⟨_, _, hcode⟩ <;>
                                  simpa [BProgram.instrAt, hfn, hcode] using hins
                              have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
                              rcases ht_cases with rfl | rfl | rfl | rfl
                              · exact codeAvoidsPc_getElem ha1 hrest_get 1 ht rfl
                              · exact codeAvoidsPc_getElem ha2 hrest_get 2 ht rfl
                              · exact codeAvoidsPc_getElem ha3 hrest_get 3 ht rfl
                              · exact codeAvoidsPc_getElem ha4 hrest_get 4 ht rfl
                            exact oneStep hins_eq hnx htg_all
  · unfold optimizeCharCodeAt
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeCharCodeAt` (`#2111`). -/
theorem charCodeAt_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeCharCodeAt bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte (optimizeCharCodeAt bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeCharCodeAt bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeCharCodeAt bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (charCodeAt_sim bp) hm

end Flick.Bytecode
