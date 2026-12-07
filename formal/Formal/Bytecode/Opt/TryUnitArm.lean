import Formal.Bytecode.Opt.TryUnitArm.TryFuseStep

/-!
# Fused `try` Calls and Pure `Unit` Tail Arm Scalar Memoization (`#981`, Commit 6)

Composes `fuseTryCalls` and `optimizeUnitMemo` into `optimizeTryUnitArm` and
proves bidirectional trace-and-outcome simulation (`tryUnitArm_sim`) and
end-to-end composition with `#980` (`tryUnitArm_translate_correct`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Applies fused `try` calls (`fuseTryCalls`) followed by pure `Unit` tail-arm
scalar result reuse (`optimizeUnitMemo`). -/
def optimizeTryUnitArm (bp : BProgram) : BProgram :=
  optimizeUnitMemo (fuseTryCalls bp)

@[simp]
theorem shell_optimizeTryUnitArm (bp : BProgram) :
    (optimizeTryUnitArm bp).shell = bp.shell := by
  simp [optimizeTryUnitArm, fuseTryCalls_shell]

/-- **Pass 6 Soundness (`#981`)**: Fused calls under `try` and pure `Unit`
`OpClass.tail` arm scalar reuse (`optimizeTryUnitArm`) preserve bidirectional
trace-and-outcome simulation (`PassSim`) for every `BProgram`. -/
theorem tryUnitArm_sim (bp : BProgram) : PassSim bp (optimizeTryUnitArm bp) :=
  PassSim.trans (fuseTryCalls_sim bp) (optimizeUnitMemo_sim (fuseTryCalls bp))

/-- End-to-end correctness of `translate` followed by `optimizeTryUnitArm` (`#981` Commit 6). -/
theorem tryUnitArm_translate_correct {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp)
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start (optimizeTryUnitArm bp).shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧
          Evaluates (stepByte (optimizeTryUnitArm bp)) oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte (optimizeTryUnitArm bp)) oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔
         Evaluates (stepByte (optimizeTryUnitArm bp)) oracle b' tr o)) :=
  PassSim.compose_translate htr (tryUnitArm_sim bp) hm

end Flick.Bytecode
