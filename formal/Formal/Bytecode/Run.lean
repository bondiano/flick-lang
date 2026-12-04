import Formal.Bytecode.Step

/-!
# Runs with their host-call traces

`Run step oracle s tr s'` runs the machine whose deterministic step is `step`
from `s` to `s'`, answering host requests with `oracle`; `tr` lists every host
request in order with the response it got. For the memory machine
(`step := stepPure prog`) a run is exactly a `MultiStep` (`Run.multiStep`); the
same definition runs the bytecode machine (`step := stepByte bp`), so the two
machines' observable behaviour, final state and host trace, is stated in one
vocabulary.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- One host request and the response the oracle gave. -/
abbrev HostEvent := HostReq × HostResp

inductive Run (step : State → StepAction) (oracle : HostOracle) :
    State → List HostEvent → State → Prop where
  | refl (s : State) : Run step oracle s [] s
  | pure {s s₁ s₂ : State} {r : RuleName} {tr : List HostEvent} :
      ¬ s.isTerminal → step s = .pure r s₁ → Run step oracle s₁ tr s₂ →
      Run step oracle s tr s₂
  | host {s s₂ : State} {r : RuleName} {req : HostReq} {k : HostResp → HostWorld → State}
      {resp : HostResp} {w : HostWorld} {tr : List HostEvent} :
      ¬ s.isTerminal → step s = .host r req k → oracle s.world req resp w →
      Run step oracle (k resp w) tr s₂ → Run step oracle s ((req, resp) :: tr) s₂

/-- A memory machine run is a `MultiStep` of the memory semantics. -/
theorem Run.multiStep {prog : Program} {oracle : HostOracle} {s s' : State}
    {tr : List HostEvent} (h : Run (stepPure prog) oracle s tr s') :
    ∃ rs, MultiStep prog oracle s rs s' := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | pure hnt hs _ ih =>
      obtain ⟨rs, hm⟩ := ih
      exact ⟨_, .cons (.pure hnt hs) hm⟩
  | host hnt hs ho _ ih =>
      obtain ⟨rs, hm⟩ := ih
      exact ⟨_, .cons (.host hnt hs ho) hm⟩

end Flick.Bytecode
