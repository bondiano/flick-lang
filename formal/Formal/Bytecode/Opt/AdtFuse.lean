import Formal.Bytecode.Opt.AdtFuse.Step

/-!
# Fused `Option` Combinator Chain Soundness (`#2115`)

Proves bidirectional trace-and-outcome simulation (`adtFuse_sim`) and
end-to-end composition with `#980` (`adtFuse_translate_correct`) for
`optimizeAdtFuse`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

private theorem stepDirect_none_midPc_af {bp : BProgram} {code : CodeId}
    (hfn : bp.getFunction code = none) (p : Nat) :
    ¬ IsAdtFuseMidPc bp code p := by
  rintro ⟨_, bf₀, _, hfn₀, _⟩
  rw [hfn] at hfn₀; nomatch hfn₀

/-- Bidirectional simulation for fused `Option` combinator chain rewriting (`#2115`). -/
theorem adtFuse_sim (bp : BProgram) : PassSim bp (optimizeAdtFuse bp) := by
  by_cases hcan : canOptimizeAdtFuse bp = true
  · let bp' := optimizeAdtFuse bp
    have hshell : bp'.shell = bp.shell := optimizeAdtFuse_shell bp
    have hdir_fn : ∀ c, bp'.getDirectFunction c = bp.getDirectFunction c :=
      getDirectFunction_optimizeAdtFuse bp
    have h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ IsAdtFuseMidPc bp c 0 :=
      fun c _ => not_adtFuseMid_zero bp c
    have h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ IsAdtFuseMidPc bp c 0 :=
      fun c _ => not_adtFuseMid_zero bp c
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp')
      (SRel := fun s b => s = b ∧ (s.isTerminal ∨ StateSafe (IsAdtFuseMidPc bp) s))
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
          exact actionSafe_to_macroCase_af hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.1 cause hm)
      | closing oid ex pf res =>
          exact actionSafe_to_macroCase_af hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.1 oid ex pf res hm)
      | discarding fs ex res =>
          exact actionSafe_to_macroCase_af hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hshell])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.1 fs ex res hm)
      | scheduling =>
          exact actionSafe_to_macroCase_af hnt
            (by simp [stepByteNoFuel, stepNoFuel, hm])
            (by simp [stepByteNoFuel, stepNoFuel, hm]; exact hnr.2.2.2 hm)
      | running =>
          cases hfr : s.frames with
          | nil =>
              have hsafe_nil : ActionSafe (IsAdtFuseMidPc bp) (stepByteNoFuel bp s) := by
                simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, State.halt]
                split
                · exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩
                · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
              exact actionSafe_to_macroCase_af hnt
                (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr]) hsafe_nil
          | cons fr rest =>
              have hfr_s : FrameSafe (IsAdtFuseMidPc bp) fr :=
                hs.frames fr (hfr ▸ List.mem_cons_self)
              have hrest_s : FramesSafe (IsAdtFuseMidPc bp) rest :=
                fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
              cases hpc : fr.pc with
              | none =>
                  exact actionSafe_to_macroCase_af hnt
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
                    (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, State.halt]
                        exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  have hnot_mid : ¬ IsAdtFuseMidPc bp code pc := hfr_s code pc hpc
                  have hfn_map : bp'.getFunction code =
                      (bp.getFunction code).map optimizeAdtFuseFn :=
                    getFunction_optimizeAdtFuse hcan code
                  cases hfn : bp.getFunction code with
                  | none =>
                      have hfn' : bp'.getFunction code = none := by rw [hfn_map, hfn]; rfl
                      have hdir_at : bp'.directInstrAt code pc = bp.directInstrAt code pc := by
                        simp [BProgram.directInstrAt, hdir_fn]
                      cases hd : bp.directInstrAt code pc with
                      | none =>
                          exact actionSafe_to_macroCase_af hnt
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hfn', hdir_at, hd])
                            (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                      BProgram.instrAt, hfn, hd, State.halt]
                                exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                      | some instr =>
                          have hnx := stepDirect_none_midPc_af hfn (pc + 1)
                          have htg : ∀ t ∈ instr.jumpTargets, ¬ IsAdtFuseMidPc bp code t :=
                            fun t _ => stepDirect_none_midPc_af hfn t
                          have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hfn', hdir_at, hd, Option.bind_none]
                            exact stepInstr_optimizeAdtFuse_eq hcan s
                              { fr with pc := some (code, pc + 1) } rest instr
                          have hsafe : ActionSafe (IsAdtFuseMidPc bp) (stepByteNoFuel bp s) := by
                            simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                       BProgram.instrAt, hfn, hd, Option.bind_none]
                            exact stepInstr_safe_in (bp := bp) (s := s)
                              (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                              h0 h0dir rfl hnx htg
                              hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                          exact actionSafe_to_macroCase_af hnt hstep_eq hsafe
                  | some bf =>
                      have hfn' : bp'.getFunction code = some (optimizeAdtFuseFn bf) := by
                        rw [hfn_map, hfn]; rfl
                      have hdir_none : bp.directInstrAt code pc = none :=
                        directInstrAt_none_of_getFunction_af hcan hfn pc
                      have hdir'_none : bp'.directInstrAt code pc = none := by
                        simp [BProgram.directInstrAt, hdir_fn,
                              show bp.getDirectFunction code = none from by
                                unfold BProgram.directInstrAt at hdir_none
                                cases hg : bp.getDirectFunction code with
                                | none => rfl
                                | some _ =>
                                    have := directInstrAt_none_of_getFunction_af hcan hfn 0
                                    unfold canOptimizeAdtFuse at hcan
                                    have hdisj := (Bool.and_eq_true _ _ |>.mp hcan).2
                                    exfalso
                                    unfold BProgram.getDirectFunction at hg
                                    generalize bp.directFunctions = dfs at hdisj hg
                                    induction dfs with
                                    | nil => nomatch hg
                                    | cons hd tl ih =>
                                        simp only [List.all_cons, Bool.and_eq_true] at hdisj
                                        dsimp only [List.find?] at hg
                                        cases hhd : hd.1 == code
                                        · rw [hhd] at hg; exact ih hdisj.2 hg
                                        · have heq := beq_iff_eq.mp hhd
                                          have hnone := hdisj.1
                                          rw [heq, hfn] at hnone; nomatch hnone]
                      have oneStep (hins_eq : bp'.instrAt code pc = bp.instrAt code pc)
                          (hnx : ¬ IsAdtFuseMidPc bp code (pc + 1))
                          (htg_all : ∀ i, bp.instrAt code pc = some i →
                            ∀ t ∈ i.jumpTargets, ¬ IsAdtFuseMidPc bp code t) :
                          MacroCase bp bp'
                            (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsAdtFuseMidPc bp) x))
                            s s := by
                        cases hins : bp.instrAt code pc with
                        | none =>
                            exact actionSafe_to_macroCase_af hnt
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins_eq, hins, hdir_none, hdir'_none])
                              (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                        hins, hdir_none, State.halt]
                                  exact actionSafe_pure ⟨hfr ▸ hs.frames, trivial, hs.conts, hs.fibers⟩)
                        | some instr =>
                            have hstep_eq : stepByteNoFuel bp' s = stepByteNoFuel bp s := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
                                         hins_eq, hins]
                              exact stepInstr_optimizeAdtFuse_eq hcan s
                                { fr with pc := some (code, pc + 1) } rest instr
                            have hsafe : ActionSafe (IsAdtFuseMidPc bp) (stepByteNoFuel bp s) := by
                              simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins]
                              exact stepInstr_safe_in (bp := bp) (s := s)
                                (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                                h0 h0dir rfl hnx (htg_all instr hins)
                                hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
                            exact actionSafe_to_macroCase_af hnt hstep_eq hsafe
                      cases hcand : adtFuseCandidate bf with
                      | none =>
                          have hno : ∀ p, ¬ IsAdtFuseMidPc bp code p := by
                            intro p ⟨_, bf₀, c₀, hfn₀, hc₀⟩
                            rw [hfn] at hfn₀; injection hfn₀ with heq; subst heq
                            rw [hcand] at hc₀; nomatch hc₀
                          exact oneStep
                            (by simp [BProgram.instrAt, hfn, hfn', optimizeAdtFuseFn, hcand])
                            (hno _) (fun _ _ t _ => hno t)
                      | some cand =>
                          by_cases hpc0 : pc = 0
                          · subst hpc0
                            exact adtFuse_entry_macro hcan hs hrest_s hnt hm hfr hpc hfn hcand
                          · have hge4 : 4 ≤ pc :=
                              Nat.le_of_not_lt fun hlt =>
                                hnot_mid ⟨⟨by omega, by omega⟩, bf, cand, hfn, hcand⟩
                            obtain ⟨hspec, ha1, ha2, ha3⟩ := adtFuseCandidate_spec hcand
                            have hrest_idx :
                                bf.code[pc]? = cand.rest[pc - 4]? := by
                              obtain ⟨k, rfl⟩ : ∃ k, pc = k + 4 := ⟨pc - 4, by omega⟩
                              cases cand with
                              | someFold _ _ _ _ _ _ =>
                                  dsimp only [AdtFuseSpec] at hspec; simp [hspec, AdtFuseCand.rest]
                              | projDropFold _ _ _ _ _ _ =>
                                  rcases hspec with ⟨hcode, _⟩; simp [hcode, AdtFuseCand.rest]
                              | noneFold _ _ _ _ _ =>
                                  dsimp only [AdtFuseSpec] at hspec; simp [hspec, AdtFuseCand.rest]
                              | boolFold _ _ _ _ _ =>
                                  rcases hspec with ⟨hcode, _⟩; simp [hcode, AdtFuseCand.rest]
                            have hins_eq : bp'.instrAt code pc = bp.instrAt code pc := by
                              obtain ⟨k, rfl⟩ : ∃ k, pc = k + 4 := ⟨pc - 4, by omega⟩
                              simp only [BProgram.instrAt, hfn, hfn', Option.bind_some]
                              cases cand with
                              | someFold _ _ _ _ _ _ =>
                                  dsimp only [AdtFuseSpec] at hspec
                                  simp [optimizeAdtFuseFn, hcand, hspec]
                              | projDropFold _ _ _ _ _ _ =>
                                  rcases hspec with ⟨hcode, _⟩
                                  simp [optimizeAdtFuseFn, hcand, hcode]
                              | noneFold _ _ _ _ _ =>
                                  dsimp only [AdtFuseSpec] at hspec
                                  simp [optimizeAdtFuseFn, hcand, hspec]
                              | boolFold _ _ _ _ _ =>
                                  rcases hspec with ⟨hcode, _⟩
                                  simp [optimizeAdtFuseFn, hcand, hcode]
                            have hnx : ¬ IsAdtFuseMidPc bp code (pc + 1) := by
                              rintro ⟨⟨_, h3⟩, _⟩; omega
                            have htg : ∀ i, bp.instrAt code pc = some i →
                                ∀ t ∈ i.jumpTargets, ¬ IsAdtFuseMidPc bp code t := by
                              intro i hins t ht ⟨⟨ht1, ht3⟩, _⟩
                              simp only [BProgram.instrAt, hfn, Option.bind_some] at hins
                              rw [hrest_idx] at hins
                              have hbad : t = 1 ∨ t = 2 ∨ t = 3 := by omega
                              rcases hbad with rfl | rfl | rfl
                              · exact codeAvoidsPc_getElem ha1 hins 1 ht rfl
                              · exact codeAvoidsPc_getElem ha2 hins 2 ht rfl
                              · exact codeAvoidsPc_getElem ha3 hins 3 ht rfl
                            exact oneStep hins_eq hnx htg
  · have hno : optimizeAdtFuse bp = bp := by simp [optimizeAdtFuse, hcan]
    rw [hno]; exact PassSim.refl bp

/-- End-to-end correctness of `Flick.Bytecode.translate` (`#980`) composed with
`optimizeAdtFuse` (`#2115`). -/
theorem adtFuse_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeAdtFuse bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeAdtFuse bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeAdtFuse bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeAdtFuse bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (adtFuse_sim bp) hm

end Flick.Bytecode
