import Formal.Bytecode.Opt.JoinCalls.Step

/-!
# Intra-Frame Join-Call Splicing Soundness (`#1855`)

Proves bidirectional trace-and-outcome simulation (`joinCalls_sim`) and
end-to-end composition with `#980` (`joinCalls_translate_correct`) for
`optimizeJoinCalls`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem optimizeJoinCallFn_of_pc_ge_8 (bp : BProgram) (bf : BFunction)
    {pc : Nat} (hpc : 8 ≤ pc) :
    (optimizeJoinCallFn bp bf).code[pc]? = bf.code[pc]? := by
  unfold optimizeJoinCallFn
  cases hcand : joinCallCandidate bp bf with
  | none => rfl
  | some c =>
      obtain ⟨hcode, _⟩ := joinCallCandidate_spec hcand
      obtain ⟨k, rfl⟩ : ∃ k, pc = k + 8 := ⟨pc - 8, by omega⟩
      rw [hcode]; rfl

theorem stepDirect_none_midPc {bp : BProgram} {code : CodeId}
    (hfn : bp.getFunction code = none) (p : Nat) :
    ¬ IsJoinCallMidPc bp code p := by
  rintro ⟨_, bf₀, _, hfn₀, _⟩
  rw [hfn] at hfn₀; nomatch hfn₀

/-- Bidirectional simulation for intra-frame join-call splicing (`#1855`). -/
theorem joinCalls_sim (bp : BProgram) : PassSim bp (optimizeJoinCalls bp) := by
  by_cases hcan : canOptimizeJoinCalls bp = true
  · let bp' := optimizeJoinCalls bp
    have hshell : bp'.shell = bp.shell := optimizeJoinCalls_shell bp
    have hdir : bp'.directFunctions = bp.directFunctions := optimizeJoinCalls_directFunctions bp
    have hdir_fn : ∀ c, bp'.getDirectFunction c = bp.getDirectFunction c :=
      getDirectFunction_optimizeJoinCalls bp
    have h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ IsJoinCallMidPc bp c 0 :=
      fun c _ => not_joinCallMid_zero bp c
    have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ IsJoinCallMidPc bp c 0 :=
      fun c _ => not_joinCallMid_zero bp c
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ StateSafe (IsJoinCallMidPc bp) s)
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
          exact actionSafe_to_macroCase_jc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_jc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_jc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_jc hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsJoinCallMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_jc hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsJoinCallMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsJoinCallMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_jc hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsJoinCallMidPc bp code pc := hfr_s code pc hpc
                  have hfn_map : bp'.getFunction code =
                      (bp.getFunction code).map (optimizeJoinCallFn bp) :=
                    getFunction_optimizeJoinCalls hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      have hfn' : bp'.getFunction code = none := by rw [hfn_map, hfn]; rfl
                      have hdir_at : bp'.directInstrAt code pc = bp.directInstrAt code pc := by
                        simp [BProgram.directInstrAt, hdir_fn]
                      cases hd : bp.directInstrAt code pc with
                      | none =>
                          exact actionSafe_to_macroCase_jc hnt
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hfn', hdir_at, hd])
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hd, State.halt]
                                exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                      | some instr =>
                          have hnx := stepDirect_none_midPc hfn (pc + 1)
                          have htg : ∀ t ∈ instr.jumpTargets, ¬ IsJoinCallMidPc bp code t :=
                            fun t _ => stepDirect_none_midPc hfn t
                          have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hfn', hdir_at, hd, Option.bind_none]
                            exact stepInstr_optimizeJoinCalls_eq hcan s
                              { fr with pc := some (code, pc + 1) } rest instr
                          have hsafe : ActionSafe (IsJoinCallMidPc bp) (stepByteNoFuel bp s) := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hd, Option.bind_none]
                            exact stepInstr_safe_in (bp := bp) (s := s)
                              (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                              h0 h0dir rfl hnx htg
                              hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                          exact actionSafe_to_macroCase_jc hnt hstep_eq hsafe
                  | some bf =>
                      have hfn' : bp'.getFunction code = some (optimizeJoinCallFn bp bf) := by
                        rw [hfn_map, hfn]; rfl
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsJoinCallMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsJoinCallMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ StateSafe (IsJoinCallMidPc bp) x) s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            have hd : bp.directInstrAt code pc = none :=
                              directInstrAt_none_of_getFunction hcan hfn pc
                            have hd' : bp'.directInstrAt code pc = none := by
                              unfold BProgram.directInstrAt; rw [hdir_fn]; exact hd
                            exact actionSafe_to_macroCase_jc hnt
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins_eq, hins, hd, hd'])
                              (by simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                             hins, hd, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have heq_step : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_optimizeJoinCalls_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest instr
                            have hsafe_step : ActionSafe (IsJoinCallMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe_in (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                h0 h0dir rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_jc hnt heq_step hsafe_step
                      cases hcand : joinCallCandidate bp bf with
                      | none =>
                          have hnot_jc : ∀ p, ¬ IsJoinCallMidPc bp code p := by
                            rintro p ⟨_, bf₀, c₀, hfn₀, hc₀⟩
                            rw [hfn] at hfn₀; injection hfn₀ with hEq; subst hEq
                            rw [hcand] at hc₀; nomatch hc₀
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn, hfn', optimizeJoinCallFn, hcand])
                            (hnot_jc (pc + 1))
                            (fun _ _ t _ => hnot_jc t)
                      | some cand =>
                          obtain ⟨hbf_code, _, _, _, _, ha1, ha2, ha3, ha4, ha5, ha6⟩ :=
                            joinCallCandidate_spec hcand
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact joinCall_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · by_cases hpc7 : pc = 7
                            · subst hpc7
                              have hins_eq : bp'.instrAt code 7 = bp.instrAt code 7 := by
                                simp [BProgram.instrAt, hfn, hfn', optimizeJoinCallFn, hcand, hbf_code]
                              have hnx : ¬ IsJoinCallMidPc bp code 8 := by
                                rintro ⟨⟨_, h16⟩, _⟩; omega
                              have htg_all : ∀ i, bp.instrAt code 7 = some i →
                                  ∀ t ∈ i.jumpTargets, ¬ IsJoinCallMidPc bp code t := by
                                intro i hins t ht
                                simp [BProgram.instrAt, hfn, hbf_code] at hins
                                subst hins
                                nomatch ht
                              exact oneStep hins_eq hnx htg_all
                            · have hpc_ge8 : pc ≥ 8 := Classical.byContradiction fun hlt =>
                                hnot_mid ⟨⟨by omega, by omega⟩, bf, cand, hfn, hcand⟩
                              obtain ⟨k, rfl⟩ : ∃ k, pc = k + 8 := ⟨pc - 8, by omega⟩
                              have hins_eq : bp'.instrAt code (k + 8) = bp.instrAt code (k + 8) := by
                                simp [BProgram.instrAt, hfn, hfn', optimizeJoinCallFn, hcand, hbf_code]
                              have hnx : ¬ IsJoinCallMidPc bp code (k + 8 + 1) := by
                                rintro ⟨⟨_, h16⟩, _⟩; omega
                              have htg_all : ∀ i, bp.instrAt code (k + 8) = some i →
                                  ∀ t ∈ i.jumpTargets, ¬ IsJoinCallMidPc bp code t := by
                                intro i hins t ht ⟨⟨ht1, ht6⟩, _⟩
                                simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                                have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
                                rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
                                · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                                · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                                · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl
                                · exact codeAvoidsPc_getElem ha4 hins 4 ht rfl
                                · exact codeAvoidsPc_getElem ha5 hins 5 ht rfl
                                · exact codeAvoidsPc_getElem ha6 hins 6 ht rfl
                              exact oneStep hins_eq hnx htg_all
  · unfold optimizeJoinCalls
    rw [ite_eq_right hcan]
    exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeJoinCalls` (`#1855`). -/
theorem joinCalls_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeJoinCalls bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte (optimizeJoinCalls bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeJoinCalls bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeJoinCalls bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (joinCalls_sim bp) hm

end Flick.Bytecode
