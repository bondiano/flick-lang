import Formal.Bytecode.Contract
import FormalCert.Gen.Contract
import FormalCert.Gen.Gate

/-!
# One contract, down to the bytecode that the VM runs

`Shop.Gate.admit` of `flick-core/src/ir/lower/contracts/replay_tests/Gate.fl`:

```text
let admit closed
where
  ensure (fun open -> open != closed)
=
  if closed then opposite closed else true
```

`admit_runs` joins the contract of the source with the bytecode of the release profile. Its
premises are the two generated files, which the compiler writes from that one source:
`Gen/Contract.lean` and `Gen/Gate.lean`. After it every link is broken once.
-/

namespace Flick.Bytecode.Gate

open Flick.MemoryMachine Flick.Contract.Gen

/-- What `admit` has to return, written by hand. -/
def expected : Bool → Bool
  | true => false
  | false => true

theorem agrees_release : agrees shop admit fuel release.program 1 = true := by decide +kernel

/-- The compiler kept the branch on the argument. -/
theorem branches_release : branches release.image 1 = true := by decide +kernel

/-- **The bytecode of `admit` keeps the contract of `admit`.** From every state of the machine
with fuel for 8 steps, a call asks nothing of the host and halts with the expected `Bool`. That
satisfies the contract, and no run halts in another way. -/
theorem admit_runs (oracle : HostOracle) (closed : Bool) (self : Val) (s : State)
    (hfuel : 8 ≤ s.fuel) :
    (∀ e ∈ admit.ensures, Contract.HoldsOf shop
      (Contract.bindAll (admit.params.map (·.1)) [.bool closed] []) (.bool (expected closed)) e) ∧
    ∃ b, start release.image.shell s 1 [self, .bool closed] = some b ∧
      (∃ t, Run (stepByte release.image) oracle b [] t ∧
        t.mode = .halted (.returned (.bool (expected closed)))) ∧
      ∀ tr t o, Run (stepByte release.image) oracle b tr t → t.mode = .halted o →
        tr = [] ∧ o = .returned (.bool (expected closed)) := by
  have hsteps : callSteps release.program 1 ≤ s.fuel := Nat.le_trans (by decide +kernel) hfuel
  obtain ⟨v, b, he, hb, ⟨t, hr, ht⟩, hall⟩ :=
    contract_reaches_bytecode (oracle := oracle) admit_meets agrees_release release.recomputed
      closed (by simp [admit]) self s hsteps
  obtain ⟨b', hb', -, hall'⟩ :=
    bytecode_returns (oracle := oracle) (arg := closed) (v := expected closed) release.recomputed
      (by cases closed <;> decide +kernel) self s hsteps
  obtain rfl : b = b' := Option.some.inj (hb ▸ hb')
  obtain ⟨-, hv⟩ := hall' [] t _ hr ht
  obtain rfl : v = expected closed := by simpa using hv
  exact ⟨he, b, hb, ⟨t, hr, ht⟩, hall⟩

/-- info: 'Flick.Bytecode.Gate.admit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_runs

/-! ## Each link broken -/

/-- The helper returns its argument. For an open gate the program is still right, so a run of it
would show nothing. -/
theorem other_helper_refused :
    returned other_way.program 1 false = some (expected false) ∧
      agrees shop admit fuel other_way.program 1 = false := by decide +kernel

/-- The other profile calls the helper through the heap, which is outside the fragment: no claim
about the release profile says anything of it. -/
theorem development_refused :
    returned development.program 1 true = none ∧
      agrees shop admit fuel development.program 1 = false := by decide +kernel

/-- The program with the results of its branches exchanged. -/
def exchanged : Program :=
  { release.program with
    functions := release.program.functions.map fun
      | (c, ⟨ps, .mk is (.branch l t e)⟩) => (c, ⟨ps, .mk is (.branch l e t)⟩)
      | f => f }

theorem exchanged_refused : agrees shop admit fuel exchanged 1 = false := by decide +kernel

/-- The bytecode with each jump one instruction further. -/
def jumps_further : BProgram :=
  { release.image with
    functions := release.image.functions.map fun (c, f) => (c, { f with
      code := f.code.map fun
        | .branch l t e => .branch l (t + 1) e
        | i => i }) }

theorem jump_refused : translate release.program ≠ .ok jumps_further := by decide +kernel

/-- The bytecode of the other programs. -/
theorem other_bytecode_refused :
    translate release.program ≠ .ok other_way.image ∧
      translate release.program ≠ .ok development.image := by decide +kernel

end Flick.Bytecode.Gate
