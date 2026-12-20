import Formal.Bytecode.Opt.TaggedSumReturn.Macro

/-!
# 2-Tag Sum Multi-Register Return Soundness (`#2117`)

Proves bidirectional trace-and-outcome simulation (`taggedSumReturn_sim`) and
end-to-end composition with `#980` (`taggedSumReturn_translate_correct`) for
`optimizeTaggedSumReturn`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem actionSafe_to_macroCase_ts {bp bp' : BProgram}
    {vT : LitVal} {vF : Option LitVal} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (BadTaggedSum bp vT vF) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (BadTaggedSum bp vT vF) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck => exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

/-- Bidirectional simulation for 2-tag sum multi-register returns (`#2117`). -/
theorem taggedSumReturn_sim (bp : BProgram) : PassSim bp (optimizeTaggedSumReturn bp) := by
  by_cases hcan : canTaggedSumReturn bp = true
  · cases hpay : firstTaggedSumPayloads bp with
    | none =>
        have heq : optimizeTaggedSumReturn bp = bp := by
          simp [optimizeTaggedSumReturn, hcan, hpay]
        rw [heq]; exact PassSim.refl bp
    | some pay =>
        rcases pay with ⟨vT, vF⟩
        let bp' := optimizeTaggedSumReturn bp
        let sretCode := freshSumCodeId bp
        have hshell : bp'.shell = bp.shell := optimizeTaggedSumReturn_shell bp
        have h0fn : ∀ c, (bp.getFunction c).isSome = true → ¬ BadTaggedSum bp vT vF c 0 :=
          fun c hc => not_badTaggedSum_zero_fn c hc
        have h0sh : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ BadTaggedSum bp vT vF c 0 := by
          intro c hc; rw [shell_getFunction_isSome] at hc; exact h0fn c hc
        have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ BadTaggedSum bp vT vF c 0 :=
          fun c hc => not_badTaggedSum_zero_dir c hc
        apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
          (SRel := fun s b => s = b ∧ StateSafe (BadTaggedSum bp vT vF) s)
        · intro s code args b hb
          refine ⟨b, ?_, rfl, StateSafe.with_fuel 0 (start_safe_in h0sh hb)⟩
          rw [hshell]; exact hb
        · rintro s b ⟨rfl, _⟩; rfl
        · rintro s b o ⟨rfl, _⟩ hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
        · rintro s b o' ⟨rfl, _⟩ hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
        · rintro s b ⟨rfl, _⟩; exact Iff.rfl
        · rintro s b ⟨rfl, hs⟩ hnt
          have hnr := stepNonRunning_safe_in (bp := bp) h0sh hs
          cases hm : s.mode with
          | halted out => exact False.elim (hnt ⟨out, hm⟩)
          | unwinding cause =>
              exact actionSafe_to_macroCase_ts hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
                (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
          | closing oid ex pf res =>
              exact actionSafe_to_macroCase_ts hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm])
                (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
          | discarding fs ex res =>
              exact actionSafe_to_macroCase_ts hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
                (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
          | scheduling =>
              exact actionSafe_to_macroCase_ts hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm])
                (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
          | running =>
              cases hfr : s.frames with
              | nil =>
                  have hsafe_nil : ActionSafe (BadTaggedSum bp vT vF) (stepByteNoFuel bp s) := by
                    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                    split
                    · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                    · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
                  exact actionSafe_to_macroCase_ts hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
              | cons fr rest =>
                  have hfr_s : FrameSafe (BadTaggedSum bp vT vF) fr :=
                    hs.frames fr (hfr ▸ List.mem_cons_self)
                  have hrest_s : FramesSafe (BadTaggedSum bp vT vF) rest :=
                    fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
                  cases hpc : fr.pc with
                  | none =>
                      exact actionSafe_to_macroCase_ts hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                            exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                  | some cp =>
                      rcases cp with ⟨code, pc⟩
                      have hnot_bad : ¬ BadTaggedSum bp vT vF code pc := hfr_s code pc hpc
                      have hnot_mid : ¬ IsTaggedSumMidPc bp vT vF code pc :=
                        fun h => hnot_bad (.inl h)
                      have hfn' := getFunction_optimizeTaggedSumReturn hcan hpay code
                      cases hfn : bp.getFunction code with
                      | none =>
                          -- Must be an existing direct function in `bp.directFunctions`.
                          cases hdir : bp.getDirectFunction code with
                          | none =>
                              exact False.elim (hnot_bad (.inr ⟨by simp [hfn], by simp [hdir]⟩))
                          | some dbf =>
                              have hne_sret : code ≠ sretCode := by
                                intro heq; rw [heq, getDirectFunction_freshSumCodeId_none bp] at hdir
                                nomatch hdir
                              have hins_none : bp.instrAt code pc = none := by
                                simp [BProgram.instrAt, hfn]
                              have hins'_none : bp'.instrAt code pc = none := by
                                simp [bp', BProgram.instrAt, hfn', hfn]
                              have hdir_eq : bp'.directInstrAt code pc = bp.directInstrAt code pc := by
                                simp [bp', BProgram.directInstrAt,
                                      getDirectFunction_optimizeTaggedSumReturn_ne hcan hpay hne_sret]
                              have hnot_none : ¬ ((bp.getFunction code).isNone = true ∧
                                  (bp.getDirectFunction code).isNone = true) := by
                                simp [hdir]
                              have hnot_mid_any : ∀ p, ¬ IsTaggedSumMidPc bp vT vF code p := by
                                rintro p ⟨_, bf', _, hfn2, _⟩; rw [hfn] at hfn2; nomatch hfn2
                              cases hdins : bp.directInstrAt code pc with
                              | none =>
                                  exact actionSafe_to_macroCase_ts hnt
                                    (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                                   hins_none, hins'_none, hdir_eq, hdins])
                                    (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                                   hins_none, hdins, State.halt]
                                        exact actionSafe_pure
                                          ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                              | some instr =>
                                  have hpre := no_taggedSum_in_bp_dir hcan hdins
                                  have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                                    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                               hins_none, hins'_none, hdir_eq, hdins]
                                    exact stepInstr_preTaggedSum_eq hcan hpay s
                                      { fr with pc := some (code, pc + 1) } rest hpre
                                  have hnx : ¬ BadTaggedSum bp vT vF code (pc + 1) := by
                                    rintro (h | h); exact hnot_mid_any _ h; exact hnot_none h
                                  have htg : ∀ t ∈ instr.jumpTargets, ¬ BadTaggedSum bp vT vF code t := by
                                    intro t _; rintro (h | h); exact hnot_mid_any _ h; exact hnot_none h
                                  have hsafe : ActionSafe (BadTaggedSum bp vT vF) (stepByteNoFuel bp s) := by
                                    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                               hins_none, hdins]
                                    exact stepInstr_safe_in (bp := bp) (s := s)
                                      (f := { fr with pc := some (code, pc + 1) })
                                      (rest := rest) h0sh h0dir rfl hnx htg
                                      hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                                  exact actionSafe_to_macroCase_ts hnt hstep_eq hsafe
                      | some bf =>
                          have hne_sret : code ≠ sretCode := by
                            intro heq; rw [heq, getFunction_freshSumCodeId_none bp] at hfn
                            nomatch hfn
                          have hdir_bp : bp.directInstrAt code pc = none :=
                            directInstrAt_none_of_getFunction_ts hcan hfn pc
                          have hdir_bp' : bp'.directInstrAt code pc = none := by
                            rw [BProgram.directInstrAt,
                                getDirectFunction_optimizeTaggedSumReturn_ne hcan hpay hne_sret]
                            exact hdir_bp
                          have hnot_none : ¬ ((bp.getFunction code).isNone = true ∧
                              (bp.getDirectFunction code).isNone = true) := by
                            simp [hfn]
                          have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                              (hnx_mid : ¬ IsTaggedSumMidPc bp vT vF code (pc + 1))
                              (htg_mid : ∀ i, bp.instrAt code pc = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsTaggedSumMidPc bp vT vF code t) :
                              MacroCase bp bp'
                                (fun x y => x = y ∧ StateSafe (BadTaggedSum bp vT vF) x) s s := by
                            have hnx : ¬ BadTaggedSum bp vT vF code (pc + 1) := by
                              rintro (h | h); exact hnx_mid h; exact hnot_none h
                            have htg_all : ∀ i, bp.instrAt code pc = some i →
                                ∀ t ∈ i.jumpTargets, ¬ BadTaggedSum bp vT vF code t := by
                              intro i hins t ht
                              rintro (h | h); exact htg_mid i hins t ht h; exact hnot_none h
                            cases hins : bp.instrAt code pc with
                            | none =>
                                exact actionSafe_to_macroCase_ts hnt
                                  (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                                 hins_eq, hins, hdir_bp, hdir_bp'])
                                  (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                                 hins, hdir_bp, State.halt]
                                      exact actionSafe_pure
                                        ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                            | some instr =>
                                have hpre := no_taggedSum_in_bp_fn hcan hins
                                have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                                  simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins_eq, hins]
                                  exact stepInstr_preTaggedSum_eq hcan hpay s
                                    { fr with pc := some (code, pc + 1) } rest hpre
                                have hsafe : ActionSafe (BadTaggedSum bp vT vF) (stepByteNoFuel bp s) := by
                                  simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                                  exact stepInstr_safe_in (bp := bp) (s := s)
                                    (f := { fr with pc := some (code, pc + 1) })
                                    (rest := rest) h0sh h0dir rfl hnx (htg_all instr hins)
                                    hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                                exact actionSafe_to_macroCase_ts hnt hstep_eq hsafe
                          cases hmatch : taggedSumMatch bp vT vF bf with
                          | none =>
                              exact oneStep
                                (by simp [bp', BProgram.instrAt, hfn', hfn, optimizeTaggedSumFn, hmatch])
                                (by rintro ⟨_, bf', c', hfn2, hm2⟩
                                    rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                    rw [hmatch] at hm2; nomatch hm2)
                                (by intro i _ t _ ⟨_, bf', c', hfn2, hm2⟩
                                    rw [hfn] at hfn2; injection hfn2 with hEq; subst hEq
                                    rw [hmatch] at hm2; nomatch hm2)
                          | some cand =>
                              by_cases hpc0 : pc = 0
                              · subst hpc0
                                exact taggedSumReturn_entry_macro hcan hpay hs hrest_s hnt hm hfr
                                  hpc hfn hmatch
                              · have hge4 : 4 ≤ pc := by
                                  apply Nat.le_of_not_lt; intro hlt
                                  have h13 : pc = 1 ∨ pc = 2 ∨ pc = 3 := by omega
                                  exact hnot_mid ⟨h13, bf, cand, hfn, hmatch⟩
                                obtain ⟨hcand, _, _⟩ := taggedSumMatch_spec hmatch
                                obtain ⟨_, ha1, ha2, ha3, hspec⟩ := taggedSumCandidate_spec hcand
                                have hcode_eq : ∀ k, bf.code[k + 4]? = cand.rest[k]? := by
                                  intro k
                                  cases hdst : cand.dst with
                                  | some d =>
                                      rw [hdst] at hspec; dsimp only at hspec; rw [hspec.1]; rfl
                                  | none =>
                                      rw [hdst] at hspec; dsimp only at hspec; rw [hspec.1]; rfl
                                exact oneStep
                                  (by simp [bp', BProgram.instrAt, hfn', hfn,
                                            optimizeTaggedSumFn_of_pc_ge_4 _ _ _ _ _ hge4])
                                  (by rintro ⟨h13, _⟩; omega)
                                  (by intro i hins t ht ⟨h13, _⟩
                                      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 4 := ⟨pc - 4, by omega⟩
                                      simp only [BProgram.instrAt, hfn, Option.bind_some,
                                                 hcode_eq] at hins
                                      rcases h13 with rfl | rfl | rfl
                                      · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                                      · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                                      · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl)
  · have heq : optimizeTaggedSumReturn bp = bp := by simp [optimizeTaggedSumReturn, hcan]
    rw [heq]; exact PassSim.refl bp

/-- End-to-end correctness of `Flick.Bytecode.translate` (`#980`) composed with
2-tag sum multi-register return optimization (`#2117`). -/
theorem taggedSumReturn_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeTaggedSumReturn bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeTaggedSumReturn bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeTaggedSumReturn bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeTaggedSumReturn bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (taggedSumReturn_sim bp) hm

end Flick.Bytecode
