import Formal.Bytecode.Opt.Sim.FuelStep

/-!
# Fuel-Erased Bytecode Optimization Simulation Layer (#981)

Re-exports `Sim.Rel` / `Sim.FuelStep` and proves fuel-erasure equivalence
(`Run_stepByte_iff_NoFuel`) plus the reusable `(m ≥ 1, n ≥ 1)` deterministic
macro-step simulation builder `PassSim.of_macro_sim`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Fuel-erased `n`-step pure chain (`n` steps, all non-terminal at dispatch). -/
inductive PureChain (step : State → StepAction) : Nat → State → State → Prop where
  | zero (s : State) : PureChain step 0 s s
  | succ {n : Nat} {s s₁ s₂ : State} {r : RuleName} :
      ¬ s.isTerminal → step s = .pure r s₁ → PureChain step n s₁ s₂ →
      PureChain step (n + 1) s s₂

theorem Run_stepByte_iff_NoFuel {bp : BProgram} {oracle : HostOracle} {s : State}
    {tr : List HostEvent} {o : Outcome} :
    Evaluates (stepByte bp) oracle s tr o ↔
      (o ≠ .fault .outOfFuel ∧
        ∃ s', Run (stepByteNoFuel bp) oracle { s with fuel := 0 } tr s' ∧ s'.mode = .halted o) := by
  refine and_congr_right fun hoof => ⟨?_, ?_⟩
  · rintro ⟨_, _, hrun, hmode⟩
    have go : ∀ {x x' : State} {tr : List HostEvent},
        Run (stepByte bp) oracle x tr x' → x'.mode = .halted o →
        ∃ y', Run (stepByteNoFuel bp) oracle { x with fuel := 0 } tr y' ∧ y'.mode = .halted o := by
      intro x x' tr hr
      induction hr with
      | refl x => intro hm; exact ⟨{ x with fuel := 0 }, .refl _, hm⟩
      | @pure x x₁ x₂ _ _ hnt hs htail ih =>
          intro hm
          cases hf : x.fuel with
          | zero =>
              have hterm : x₁.mode = .halted (.fault .outOfFuel) := by
                cases hmx : x.mode with
                | halted out => exact False.elim (hnt ⟨out, hmx⟩)
                | _ =>
                    simp [stepByte, stepWith, hf, hmx, State.halt] at hs
                    exact congrArg State.mode hs.2.symm
              have hstop : x₂ = x₁ := by
                cases htail with
                | refl => rfl
                | pure hnt₁ => exact False.elim (hnt₁ ⟨_, hterm⟩)
                | host hnt₁ => exact False.elim (hnt₁ ⟨_, hterm⟩)
              subst hstop
              rw [hm] at hterm
              injection hterm with hEq
              exact False.elim (hoof hEq)
          | succ f =>
              have hxeq : x = { x with fuel := f + 1 } := by
                cases x; dsimp only at hf; subst hf; rfl
              rw [hxeq, stepByte_succ, state_fuel_idem, stepByteNoFuel_fuel] at hs
              cases h0 : stepByteNoFuel bp { x with fuel := 0 } with
              | stuck | host _ _ _ => rw [h0] at hs; simp [actionWithFuel] at hs
              | pure r₀ s₀ =>
                  rw [h0] at hs; simp [actionWithFuel] at hs
                  obtain ⟨_, rfl⟩ := hs
                  obtain ⟨y', hy', hmy'⟩ := ih hm
                  have h0_fuel : s₀.fuel = 0 := by
                    have hst := stepByteNoFuel_fuel bp { x with fuel := 0 } 0
                    rw [state_fuel_idem, h0] at hst
                    simp [actionWithFuel] at hst
                    exact congrArg State.fuel hst
                  have h1eq : { { s₀ with fuel := f } with fuel := 0 } = s₀ := by
                    cases s₀; dsimp only at h0_fuel; subst h0_fuel; rfl
                  rw [h1eq] at hy'
                  exact ⟨y', .pure (fun ⟨o₀, ho₀⟩ => hnt ⟨o₀, ho₀⟩) h0 hy', hmy'⟩
      | @host x _ _ _ k resp w _ hnt hs hor _ ih =>
          intro hm
          cases hf : x.fuel with
          | zero =>
              cases hmx : x.mode <;>
                simp [stepByte, stepWith, hf, hmx] at hs
          | succ f =>
              have hxeq : x = { x with fuel := f + 1 } := by
                cases x; dsimp only at hf; subst hf; rfl
              rw [hxeq, stepByte_succ, state_fuel_idem, stepByteNoFuel_fuel] at hs
              cases h0 : stepByteNoFuel bp { x with fuel := 0 } with
              | stuck | pure _ _ => rw [h0] at hs; simp [actionWithFuel] at hs
              | host r₀ req₀ k₀ =>
                  rw [h0] at hs; simp [actionWithFuel] at hs
                  obtain ⟨_, rfl, hk⟩ := hs
                  have hkeq : { k resp w with fuel := 0 } = k₀ resp w := by
                    have hfun := congrFun (congrFun hk.symm resp) w
                    have h0_fuel : (k₀ resp w).fuel = 0 := by
                      have hst := stepByteNoFuel_fuel bp { x with fuel := 0 } 0
                      rw [state_fuel_idem, h0] at hst
                      simp [actionWithFuel] at hst
                      exact congrArg State.fuel (congrFun (congrFun hst resp) w)
                    rw [hfun]
                    cases hkw : k₀ resp w
                    rw [hkw] at h0_fuel
                    dsimp only at h0_fuel
                    subst h0_fuel; rfl
                  obtain ⟨y', hy', hmy'⟩ := ih hm
                  rw [hkeq] at hy'
                  exact ⟨y', .host (fun ⟨o₀, ho₀⟩ => hnt ⟨o₀, ho₀⟩) h0 hor hy', hmy'⟩
    obtain ⟨y', hy', hmy'⟩ := go hrun hmode
    rw [state_fuel_idem] at hy'
    exact ⟨y', hy', hmy'⟩
  · rintro ⟨_, hrun, hmode⟩
    have go : ∀ {x x' : State} {tr : List HostEvent},
        Run (stepByteNoFuel bp) oracle x tr x' → x.fuel = 0 →
        ∃ F y', Run (stepByte bp) oracle { x with fuel := F } tr y' ∧ y'.mode = x'.mode := by
      intro x x' tr hr
      induction hr with
      | refl x => intro _; exact ⟨0, { x with fuel := 0 }, .refl _, rfl⟩
      | @pure x x₁ _ r _ hnt hs _ ih =>
          intro hfx
          have hx0 : { x with fuel := 0 } = x := by
            cases x; dsimp only at hfx; subst hfx; rfl
          have hx1 : x₁.fuel = 0 := by
            have h := stepByteNoFuel_fuel bp x 0
            rw [hx0, hs] at h
            simp [actionWithFuel] at h
            exact congrArg State.fuel h
          obtain ⟨F, y', hy', hmy'⟩ := ih hx1
          have hstep : stepByte bp { x with fuel := F + 1 } = .pure r { x₁ with fuel := F } := by
            rw [stepByte_succ, stepByteNoFuel_fuel, hx0, hs]; rfl
          exact ⟨F + 1, y', .pure (fun ⟨o₀, ho₀⟩ => hnt ⟨o₀, ho₀⟩) hstep hy', hmy'⟩
      | @host x _ r req k resp w _ hnt hs hor _ ih =>
          intro hfx
          have hx0 : { x with fuel := 0 } = x := by
            cases x; dsimp only at hfx; subst hfx; rfl
          have hk0 : (k resp w).fuel = 0 := by
            have h := stepByteNoFuel_fuel bp x 0
            rw [hx0, hs] at h
            simp [actionWithFuel] at h
            exact congrArg State.fuel (congrFun (congrFun h resp) w)
          obtain ⟨F, y', hy', hmy'⟩ := ih hk0
          have hstep : stepByte bp { x with fuel := F + 1 } =
              .host r req (fun rp wl => { k rp wl with fuel := F }) := by
            rw [stepByte_succ, stepByteNoFuel_fuel, hx0, hs]; rfl
          exact ⟨F + 1, y', .host (fun ⟨o₀, ho₀⟩ => hnt ⟨o₀, ho₀⟩) hstep hor hy', hmy'⟩
    obtain ⟨F, y', hy', hmy'⟩ := go hrun rfl
    rw [state_fuel_idem] at hy'
    exact ⟨F, y', hy', hmy'.trans hmode⟩

/-- Step-case witness for deterministic fuel-erased `(m ≥ 1, n ≥ 1)` macro-steps. -/
inductive MacroCase (bp bp' : BProgram) (SRel : State → State → Prop) (s b : State) : Prop where
  | pure {m n : Nat} {s' b' : State} :
      PureChain (stepByteNoFuel bp) (m + 1) s s' →
      PureChain (stepByteNoFuel bp') (n + 1) b b' →
      SRel s' b' →
      MacroCase bp bp' SRel s b
  | host {r₁ r₂ : RuleName} {req : HostReq}
      {k₁ k₂ : HostResp → HostWorld → State} :
      stepByteNoFuel bp s = .host r₁ req k₁ →
      stepByteNoFuel bp' b = .host r₂ req k₂ →
      (∀ resp w, SRel (k₁ resp w) (k₂ resp w)) →
      MacroCase bp bp' SRel s b
  | stuck :
      stepByteNoFuel bp s = .stuck →
      stepByteNoFuel bp' b = .stuck →
      MacroCase bp bp' SRel s b

/-- Indexed fuel-erased run (counting steps for strong induction). -/
inductive RunN (step : State → StepAction) (oracle : HostOracle) :
    Nat → State → List HostEvent → State → Prop where
  | refl (s : State) : RunN step oracle 0 s [] s
  | pure {k : Nat} {s s₁ s₂ : State} {r : RuleName} {tr : List HostEvent} :
      ¬ s.isTerminal → step s = .pure r s₁ → RunN step oracle k s₁ tr s₂ →
      RunN step oracle (k + 1) s tr s₂
  | host {k : Nat} {s s₂ : State} {r : RuleName} {req : HostReq}
      {cont : HostResp → HostWorld → State} {resp : HostResp} {w : HostWorld}
      {tr : List HostEvent} :
      ¬ s.isTerminal → step s = .host r req cont → oracle s.world req resp w →
      RunN step oracle k (cont resp w) tr s₂ →
      RunN step oracle (k + 1) s ((req, resp) :: tr) s₂

theorem Run_iff_RunN {step : State → StepAction} {oracle : HostOracle} {s s' : State}
    {tr : List HostEvent} :
    Run step oracle s tr s' ↔ ∃ k, RunN step oracle k s tr s' := by
  constructor
  · intro h; induction h with
    | refl s => exact ⟨0, .refl s⟩
    | pure hnt hs _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .pure hnt hs hk⟩
    | host hnt hs ho _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .host hnt hs ho hk⟩
  · rintro ⟨k, h⟩; induction h with
    | refl s => exact .refl s
    | pure hnt hs _ ih => exact .pure hnt hs ih
    | host hnt hs ho _ ih => exact .host hnt hs ho ih

theorem PureChain.prepend_run {step : State → StepAction} {oracle : HostOracle} :
    ∀ {n : Nat} {s s₁ s₂ : State} {tr : List HostEvent},
      PureChain step n s s₁ → Run step oracle s₁ tr s₂ → Run step oracle s tr s₂
  | 0, _, _, _, _, .zero _, hr => hr
  | _ + 1, _, _, _, _, .succ hnt hs hc, hr => .pure hnt hs (hc.prepend_run hr)

theorem PureChain.peel_runN {step : State → StepAction} {oracle : HostOracle} :
    ∀ {n k : Nat} {s s₁ s₂ : State} {tr : List HostEvent},
      PureChain step n s s₁ → RunN step oracle k s tr s₂ → s₂.isTerminal →
      ∃ j, j + n = k ∧ RunN step oracle j s₁ tr s₂
  | 0, k, _, _, _, _, .zero _, hr, _ => ⟨k, Nat.add_zero k, hr⟩
  | _ + 1, 0, _, _, _, _, .succ hnt _ _, .refl _, hterm => False.elim (hnt hterm)
  | _ + 1, _ + 1, _, _, _, _, .succ _ hs hc, .pure _ hs' hr, hterm => by
      rw [hs] at hs'
      injection hs' with _ hEq
      subst hEq
      obtain ⟨j, _, hr'⟩ := hc.peel_runN hr hterm
      exact ⟨j, by omega, hr'⟩
  | _ + 1, _ + 1, _, _, _, _, .succ _ hs _, .host _ hs' _ _, _ => by
      rw [hs] at hs'; nomatch hs'

/-- Reusable `(m ≥ 1, n ≥ 1)` deterministic macro-step builder for `PassSim`. -/
theorem PassSim.of_macro_sim {bp bp' : BProgram} (SRel : State → State → Prop)
    (hstart : ∀ s code args b, start bp.shell s code args = some b →
      ∃ b', start bp'.shell s code args = some b' ∧ SRel { b with fuel := 0 } { b' with fuel := 0 })
    (hworld : ∀ {s b}, SRel s b → s.world = b.world)
    (hhalted_fwd : ∀ {s b o}, SRel s b → s.mode = .halted o → o ≠ .fault .outOfFuel →
      ∃ R o', OutcomeSim R o o' ∧ b.mode = .halted o')
    (hhalted_bwd : ∀ {s b o'}, SRel s b → b.mode = .halted o' → o' ≠ .fault .outOfFuel →
      ∃ R o, OutcomeSim R o o' ∧ s.mode = .halted o)
    (hterm_iff : ∀ {s b}, SRel s b → (s.isTerminal ↔ b.isTerminal))
    (hstep : ∀ {s b}, SRel s b → ¬ s.isTerminal → MacroCase bp bp' SRel s b) :
    PassSim bp bp' := by
  refine ⟨fun s₀ code args b₀ hb₀ => ?_⟩
  obtain ⟨b'₀, hb'₀, hrel₀⟩ := hstart s₀ code args b₀ hb₀
  refine ⟨b'₀, hb'₀, ?_, ?_⟩
  · intro oracle tr o hev
    rw [Run_stepByte_iff_NoFuel] at hev
    obtain ⟨hoof, s_end, hrun, hmode⟩ := hev
    obtain ⟨k, hrunN⟩ := Run_iff_RunN.mp hrun
    have fwd : ∀ (K : Nat), ∀ {s b : State} {tr : List HostEvent},
        SRel s b → RunN (stepByteNoFuel bp) oracle K s tr s_end →
        ∃ R o' b_end, OutcomeSim R o o' ∧
          Run (stepByteNoFuel bp') oracle b tr b_end ∧ b_end.mode = .halted o' := by
      intro K
      induction K using Nat.strongRecOn with
      | ind K ih =>
          intro s b tr hrel hr
          by_cases hts : s.isTerminal
          · cases hr with
            | refl =>
                obtain ⟨R, o', ho', hmb⟩ := hhalted_fwd hrel hmode hoof
                exact ⟨R, o', b, ho', .refl b, hmb⟩
            | pure hnt => exact False.elim (hnt hts)
            | host hnt => exact False.elim (hnt hts)
          · have htb : ¬ b.isTerminal := fun h => hts ((hterm_iff hrel).mpr h)
            cases hstep hrel hts with
            | pure hc₁ hc₂ hrel' =>
                obtain ⟨j, _, hr'⟩ := hc₁.peel_runN hr ⟨o, hmode⟩
                obtain ⟨R, o', b_end, ho', hrun', hmb⟩ := ih j (by omega) hrel' hr'
                exact ⟨R, o', b_end, ho', hc₂.prepend_run hrun', hmb⟩
            | host hs₁ hs₂ hk =>
                cases hr with
                | refl => exact False.elim (hts ⟨o, hmode⟩)
                | pure _ hs' => rw [hs₁] at hs'; nomatch hs'
                | host _ hs' hor hr' =>
                    rw [hs₁] at hs'
                    injection hs' with _ hreq hk_eq
                    subst hreq; subst hk_eq
                    obtain ⟨R, o', b_end, ho', hrun', hmb⟩ :=
                      ih _ (Nat.lt_succ_self _) (hk _ _) hr'
                    exact ⟨R, o', b_end, ho',
                      .host htb hs₂ (hworld hrel ▸ hor) hrun', hmb⟩
            | stuck hs₁ _ =>
                cases hr with
                | refl => exact False.elim (hts ⟨o, hmode⟩)
                | pure _ hs' => rw [hs₁] at hs'; nomatch hs'
                | host _ hs' => rw [hs₁] at hs'; nomatch hs'
    obtain ⟨R, o', b_end, ho', hrun', hmb⟩ := fwd k hrel₀ hrunN
    refine ⟨R, o', ho', ?_⟩
    rw [Run_stepByte_iff_NoFuel]
    exact ⟨OutcomeSim.not_oof_right hoof ho', b_end, hrun', hmb⟩
  · intro oracle tr o' hev'
    rw [Run_stepByte_iff_NoFuel] at hev'
    obtain ⟨hoof', b_end, hrun', hmode'⟩ := hev'
    obtain ⟨k, hrunN'⟩ := Run_iff_RunN.mp hrun'
    have bwd : ∀ (K : Nat), ∀ {s b : State} {tr : List HostEvent},
        SRel s b → RunN (stepByteNoFuel bp') oracle K b tr b_end →
        ∃ R o s_end, OutcomeSim R o o' ∧
          Run (stepByteNoFuel bp) oracle s tr s_end ∧ s_end.mode = .halted o := by
      intro K
      induction K using Nat.strongRecOn with
      | ind K ih =>
          intro s b tr hrel hr
          by_cases htb : b.isTerminal
          · cases hr with
            | refl =>
                obtain ⟨R, o, ho, hms⟩ := hhalted_bwd hrel hmode' hoof'
                exact ⟨R, o, s, ho, .refl s, hms⟩
            | pure hnt => exact False.elim (hnt htb)
            | host hnt => exact False.elim (hnt htb)
          · have hts : ¬ s.isTerminal := fun h => htb ((hterm_iff hrel).mp h)
            cases hstep hrel hts with
            | pure hc₁ hc₂ hrel' =>
                obtain ⟨j, _, hr'⟩ := hc₂.peel_runN hr ⟨o', hmode'⟩
                obtain ⟨R, o, s_end, ho, hrun, hms⟩ := ih j (by omega) hrel' hr'
                exact ⟨R, o, s_end, ho, hc₁.prepend_run hrun, hms⟩
            | host hs₁ hs₂ hk =>
                cases hr with
                | refl => exact False.elim (htb ⟨o', hmode'⟩)
                | pure _ hs' => rw [hs₂] at hs'; nomatch hs'
                | host _ hs' hor hr' =>
                    rw [hs₂] at hs'
                    injection hs' with _ hreq hk_eq
                    subst hreq; subst hk_eq
                    obtain ⟨R, o, s_end, ho, hrun, hms⟩ :=
                      ih _ (Nat.lt_succ_self _) (hk _ _) hr'
                    exact ⟨R, o, s_end, ho,
                      .host hts hs₁ ((hworld hrel).symm ▸ hor) hrun, hms⟩
            | stuck _ hs₂ =>
                cases hr with
                | refl => exact False.elim (htb ⟨o', hmode'⟩)
                | pure _ hs' => rw [hs₂] at hs'; nomatch hs'
                | host _ hs' => rw [hs₂] at hs'; nomatch hs'
    obtain ⟨R, o, s_end, ho, hrun, hms⟩ := bwd k hrel₀ hrunN'
    refine ⟨R, o, ho, ?_⟩
    rw [Run_stepByte_iff_NoFuel]
    exact ⟨OutcomeSim.not_oof_left hoof' ho, s_end, hrun, hms⟩

end Flick.Bytecode
