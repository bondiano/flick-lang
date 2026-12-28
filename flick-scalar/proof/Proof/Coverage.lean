import Lean
import Proof

/-! Fails unless each function Aeneas translated has its theorem `NAME_spec`,
proved from the standard axioms alone. -/

open Lean Meta Elab Command

/-- The functions of the module `FlickScalar`: its definitions that give a `Result`. -/
def functionsOfCrate : MetaM (Array Name) := do
  let env ← getEnv
  let some crate := env.getModuleIdx? `FlickScalar | throwError "FlickScalar is not imported"
  env.constants.map₁.foldM (init := #[]) fun found n info => do
    unless info matches .defnInfo _ do return found
    unless env.getModuleIdxFor? n == some crate do return found
    let runs ← forallTelescope info.type fun _ r => return r.isAppOf ``Aeneas.Std.Result
    return if runs then found.push n else found

run_cmd liftTermElabM do
  let functions ← functionsOfCrate
  if functions.isEmpty then throwError "FlickScalar has no function"
  for f in functions do
    let spec := f.appendAfter "_spec"
    unless (← getEnv).contains spec do throwError "`{f}` has no theorem `{spec}`"
    for a in ← collectAxioms spec do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "`{spec}` depends on the axiom `{a}`"
  logInfo m!"{functions.size} functions proved"
