import Formal.Bytecode.Opt.ScalarHandlers.Step

/-!
# Straight-Line Scalar Integer Tail Handler Pass Soundness (#981, Commit 5)

Proves bidirectional trace-and-outcome simulation (`scalarHandlers_sim`) and
end-to-end composition with `#980` (`scalarHandlers_translate_correct`)
unconditionally for every `BProgram` `bp` (`SRel := Eq`, zero `sorry`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem eq_macroCase {bp bp' : BProgram} {s : State} (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s) :
    MacroCase bp bp' Eq s s := by
  cases hs : stepByteNoFuel bp s with
  | stuck => exact .stuck hs (heq.trans hs)
  | pure r s1 => exact .pure (.succ hnt hs (.zero s1)) (.succ hnt (heq.trans hs) (.zero s1)) rfl
  | host r req k => exact .host hs (heq.trans hs) (fun _ _ => rfl)

theorem stepInstr_optimizeScalar_same {bp : BProgram}
    (hcan : canOptimizeScalar bp = true)
    (s : State) (f : Frame) (rest : List Frame) {instr : BInstr}
    (hpre : isPreScalar instr = true) :
    stepInstr (optimizeScalarHandlers bp) s f rest instr =
      stepInstr bp s f rest instr := by
  have hsh : (optimizeScalarHandlers bp).shell = bp.shell := shell_optimizeScalarHandlers bp
  have hglob : (optimizeScalarHandlers bp).globals = bp.globals := by
    simp [optimizeScalarHandlers, hcan]
  have hpool : (optimizeScalarHandlers bp).dictPool = bp.dictPool := by
    simp [optimizeScalarHandlers, hcan]
  have hfn_some : ∀ c, ((optimizeScalarHandlers bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeScalarHandlers hcan]; cases bp.getFunction c <;> rfl
  cases instr with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeScalarHandlers hcan, hsh]
  | tryCall _ _ _ _ _ _ _ _ _ => nomatch hpre
  | performUnitMemo _ _ _ _ => nomatch hpre
  | callDirect _ _ _ _ _ => nomatch hpre
  | tailCallDirect _ _ _ _ _ => nomatch hpre
  | returnMulti _ => nomatch hpre
  | listGetBranch _ _ _ _ _ => nomatch hpre
  | stringCharCodeAtBranch _ _ _ _ _ => nomatch hpre
  | seqNextBranch _ _ _ _ _ => nomatch hpre
  | hamtGetBranch _ _ _ _ _ _ => nomatch hpre
  | switchTag _ _ _ => nomatch hpre
  | compareOrdBranch _ _ _ _ _ => nomatch hpre
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

/-- **Pass 5 Soundness (`#981`)**: Straight-line scalar integer `OpClass.tail`
handler dispatch with folded integer captures (`optimizeScalarHandlers`)
preserves bidirectional trace-and-outcome simulation (`PassSim`) for every `BProgram`. -/
theorem scalarHandlers_sim (bp : BProgram) : PassSim bp (optimizeScalarHandlers bp) := by
  by_cases hcan : canOptimizeScalar bp = true
  · let bp' := optimizeScalarHandlers bp
    have hsh : bp'.shell = bp.shell := shell_optimizeScalarHandlers bp
    have hdir : bp.directFunctions = [] := by
      unfold canOptimizeScalar at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', optimizeScalarHandlers, hcan, hdir]
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp') (SRel := Eq)
    · intro s code args b hb
      refine ⟨b, ?_, rfl⟩
      rw [hsh]; exact hb
    · rintro s _ rfl; rfl
    · rintro s _ o rfl hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
    · rintro s _ o' rfl hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
    · rintro s _ rfl; exact Iff.rfl
    · rintro s _ rfl hnt
      cases hm : s.mode with
      | halted out => exact False.elim (hnt ⟨out, hm⟩)
      | unwinding _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hsh])
      | closing _ _ _ _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm])
      | discarding _ _ _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hsh])
      | scheduling =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm])
      | running =>
          cases hfr : s.frames with
          | nil =>
              exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr])
          | cons fr rest =>
              cases hpc : fr.pc with
              | none =>
                  exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  cases hins : bp.instrAt code pc with
                  | none =>
                      have hins' : bp'.instrAt code pc = none := by
                        simp [bp', instrAt_optimizeScalarHandlers hcan, hins]
                      exact eq_macroCase hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins, hins', hdir, hdir'])
                  | some instr =>
                      let fAdv : Frame := { fr with pc := some (code, pc + 1) }
                      have hpre : isPreScalar instr = true := instr_isPreScalar hcan hins
                      rcases optimizeScalarInstr_eq_or instr with hsame | ⟨dst, effect, op, arg, rfl, hrew⟩
                      · have hins' : bp'.instrAt code pc = some instr := by
                          simp [bp', instrAt_optimizeScalarHandlers hcan, hins, hsame]
                        refine eq_macroCase hnt ?_
                        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins, hins']
                        exact stepInstr_optimizeScalar_same hcan _ fAdv rest hpre
                      · cases hfast : scalarPerformFast bp
                            { s with frames := fAdv :: rest } fAdv rest dst effect op arg with
                        | some sFast =>
                            exact performScalar_hit_macro hcan hnt hm hfr hpc hins hfast
                        | none =>
                            have hins' : bp'.instrAt code pc = some (.performScalar dst effect op arg) := by
                              simp [bp', instrAt_optimizeScalarHandlers hcan, hins, hrew]
                            have hsB_eq : { s with mode := .running, frames := fAdv :: rest } =
                                { s with frames := fAdv :: rest } := by
                              cases s; dsimp only at hm; subst hm; rfl
                            refine eq_macroCase hnt ?_
                            unfold stepByteNoFuel stepNoFuel
                            simp only [hm, stepCode, hfr, hpc, hins, hins', stepInstr, stepFused, stepOpt]
                            rw [hsB_eq, scalarPerformFast_optimizeScalarHandlers hcan, hfast, hsh]
  · have hnoop : optimizeScalarHandlers bp = bp := by simp [optimizeScalarHandlers, hcan]
    rw [hnoop]; exact PassSim.refl bp

/-- End-to-end correctness of `translate` followed by `optimizeScalarHandlers` (`#981` Commit 5). -/
theorem scalarHandlers_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeScalarHandlers bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeScalarHandlers bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeScalarHandlers bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeScalarHandlers bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (scalarHandlers_sim bp) hm

end Flick.Bytecode
