import Formal.Bytecode.Opt.OwnedProj
import Formal.Bytecode.Opt.ListGet

/-!
# End-to-End 10-Pass Bytecode Preparation Pipeline Soundness (`#981` + `#1819` + `#1855` + `#1858`)

Chains all ten bytecode preparation passes (`poolClosedDicts`,
`specializeClosures`, `inlineShortApplies`, `optimizeOwnedProj`,
`optimizeScalarHandlers`, `optimizeTryUnitArm`, `optimizeDirectCalls`,
`optimizeScalarizeCalls`, `optimizeJoinCalls`, and `optimizeListGet`) into
`optimizeAll` and proves bidirectional trace-and-outcome simulation
(`optimizeAll_sim`) and end-to-end composition with `#980`
(`optimizeAll_translate_correct`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Full `#981` + `#1819` + `#1855` + `#1858` bytecode preparation optimization
pipeline composing all ten passes. -/
def optimizeAll (bp : BProgram) : BProgram :=
  optimizeListGet
    (optimizeJoinCalls
      (optimizeScalarizeCalls
        (optimizeDirectCalls
          (optimizeTryUnitArm
            (optimizeScalarHandlers
              (optimizeOwnedProj
                (inlineShortApplies
                  (specializeClosures
                    (poolClosedDicts bp)))))))))

/-- Bidirectional simulation for the complete 10-pass preparation pipeline
(`#981` + `#1819` + `#1855` + `#1858`). -/
theorem optimizeAll_sim (bp : BProgram) : PassSim bp (optimizeAll bp) := by
  unfold optimizeAll
  exact
    PassSim.trans (poolClosedDicts_sim bp)
      (PassSim.trans (specializeClosures_sim _)
        (PassSim.trans (shortApply_sim _)
          (PassSim.trans (ownedProjection_sim _)
            (PassSim.trans (scalarHandlers_sim _)
              (PassSim.trans (tryUnitArm_sim _)
                (PassSim.trans (directCall_sim _)
                  (PassSim.trans (scalarizeCall_sim _)
                    (PassSim.trans (joinCalls_sim _)
                      (listGet_sim _)))))))))

/-- End-to-end correctness of `Flick.Bytecode.translate` (`#980`) composed with
the complete 10-pass `#981` + `#1819` + `#1855` + `#1858` bytecode preparation
optimization pipeline. -/
theorem optimizeAll_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeAll bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeAll bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeAll bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeAll bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (optimizeAll_sim bp) hm

end Flick.Bytecode
