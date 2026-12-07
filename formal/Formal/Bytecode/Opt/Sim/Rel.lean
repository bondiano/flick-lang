import Formal.Bytecode.Sim.Correct

/-!
# Fuel-Erased Bytecode Optimization Relations and Composition (#981)

Defines `ValSim`, `CauseSim`, `OutcomeSim`, `IsScalarOutcome`, `Evaluates`, and
`PassSim`, together with `PassSim.refl`, `PassSim.trans`, `PassSim.scalar_iff`,
and `PassSim.compose_translate` (composing directly with `#980`'s
`Flick.Bytecode.translate_correct`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Relational composition of two object-ID relations. -/
def RelComp {α β γ : Type} (R₁ : α → β → Prop) (R₂ : β → γ → Prop) (x : α) (z : γ) : Prop :=
  ∃ y, R₁ x y ∧ R₂ y z

mutual
/-- Value similarity parameterized by heap `ObjId` relation `R`.
Reduces definitionally to `=` on all scalars and non-object handles. -/
def ValSim (R : ObjId → ObjId → Prop) : Val → Val → Prop
  | .unit, v => .unit = v
  | .bool b, v => .bool b = v
  | .int n, v => .int n = v
  | .str h, v => .str h = v
  | .obj id₁, .obj id₂ => R id₁ id₂
  | .cell c, v => .cell c = v
  | .owner o, v => .owner o = v
  | .arena a, v => .arena a = v
  | .arenaView a sl, v => .arenaView a sl = v
  | .var vid, v => .var vid = v
  | .lazy lid, v => .lazy lid = v
  | .iter iid, v => .iter iid = v
  | .cont cid, v => .cont cid = v
  | .fiber fid, v => .fiber fid = v
  | .reuseNull, v => .reuseNull = v
  | .agg t oc fs₁, .agg t' oc' fs₂ =>
      t = t' ∧ oc = oc' ∧ ValListSim R fs₁ fs₂
  | _, _ => False

def ValListSim (R : ObjId → ObjId → Prop) : List Val → List Val → Prop
  | [], [] => True
  | x :: xs, y :: ys => ValSim R x y ∧ ValListSim R xs ys
  | _, _ => False
end

/-- Cause similarity parameterized by `R`; `die` and `interrupt` reduce definitionally to `=`. -/
def CauseSim (R : ObjId → ObjId → Prop) : Cause → Cause → Prop
  | .die d, c => .die d = c
  | .interrupt f, c => .interrupt f = c
  | .fail v₁, .fail v₂ => ValSim R v₁ v₂
  | .combined l₁ r₁, .combined l₂ r₂ => CauseSim R l₁ l₂ ∧ CauseSim R r₁ r₂
  | _, _ => False

/-- Outcome similarity parameterized by `R`.
Reduces definitionally (`rfl`) to literal `=` on scalar returns (`unit`, `bool`,
`int`, `str`), all `FaultKind` faults, `die` defects, and `interrupt`s. -/
def OutcomeSim (R : ObjId → ObjId → Prop) : Outcome → Outcome → Prop
  | .fault f, o => .fault f = o
  | .returned .unit, o => .returned .unit = o
  | .returned (.bool b), o => .returned (.bool b) = o
  | .returned (.int n), o => .returned (.int n) = o
  | .returned (.str h), o => .returned (.str h) = o
  | .returned v₁, .returned v₂ => ValSim R v₁ v₂
  | .raised (.die d), o => .raised (.die d) = o
  | .raised (.interrupt f), o => .raised (.interrupt f) = o
  | .raised c₁, .raised c₂ => CauseSim R c₁ c₂
  | _, _ => False

/-- Outcomes whose representation contains no heap `ObjId`s. -/
def IsScalarOutcome : Outcome → Prop
  | .returned .unit | .returned (.bool _) | .returned (.int _) | .returned (.str _)
  | .fault _ | .raised (.die _) | .raised (.interrupt _) => True
  | _ => False

mutual
theorem ValSim.refl : ∀ v, ValSim Eq v v
  | .unit | .bool _ | .int _ | .str _ | .obj _ | .cell _ | .owner _ | .arena _
  | .arenaView _ _ | .var _ | .lazy _ | .iter _ | .cont _ | .fiber _ | .reuseNull => by
      simp [ValSim]
  | .agg _ _ fs => by
      simp [ValSim]; exact ValListSim.refl fs

theorem ValListSim.refl : ∀ xs, ValListSim Eq xs xs
  | [] => by simp [ValListSim]
  | x :: xs => by simp [ValListSim]; exact ⟨ValSim.refl x, ValListSim.refl xs⟩
end

mutual
theorem ValSim.trans {R₁ R₂ : ObjId → ObjId → Prop} :
    ∀ {v₁ v₂ v₃}, ValSim R₁ v₁ v₂ → ValSim R₂ v₂ v₃ → ValSim (RelComp R₁ R₂) v₁ v₃
  | .unit, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .bool _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .int _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .str _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .cell _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .owner _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .arena _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .arenaView _ _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .var _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .lazy _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .iter _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .cont _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .fiber _, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .reuseNull, v₂, v₃, h₁, h₂ => by simp [ValSim] at h₁; subst h₁; simpa [ValSim] using h₂
  | .obj _, v₂, v₃, h₁, h₂ => by
      cases v₂ <;> simp [ValSim] at h₁
      cases v₃ <;> simp [ValSim] at h₂
      exact ⟨_, h₁, h₂⟩
  | .agg _ _ fs₁, v₂, v₃, h₁, h₂ => by
      cases v₂ <;> simp [ValSim] at h₁
      obtain ⟨rfl, rfl, hfs₁⟩ := h₁
      cases v₃ <;> simp [ValSim] at h₂
      obtain ⟨rfl, rfl, hfs₂⟩ := h₂
      simp [ValSim]; exact ValListSim.trans hfs₁ hfs₂

theorem ValListSim.trans {R₁ R₂ : ObjId → ObjId → Prop} :
    ∀ {xs ys zs}, ValListSim R₁ xs ys → ValListSim R₂ ys zs → ValListSim (RelComp R₁ R₂) xs zs
  | [], ys, zs, h₁, h₂ => by
      cases ys <;> simp [ValListSim] at h₁
      cases zs <;> simp [ValListSim] at h₂ ⊢
  | _ :: _, ys, zs, h₁, h₂ => by
      cases ys <;> simp [ValListSim] at h₁
      cases zs <;> simp [ValListSim] at h₂
      simp [ValListSim]; exact ⟨ValSim.trans h₁.1 h₂.1, ValListSim.trans h₁.2 h₂.2⟩
end

theorem CauseSim.refl : ∀ c, CauseSim Eq c c
  | .die _ | .interrupt _ => by simp [CauseSim]
  | .fail v => ValSim.refl v
  | .combined l r => ⟨CauseSim.refl l, CauseSim.refl r⟩

theorem CauseSim.trans {R₁ R₂ : ObjId → ObjId → Prop} :
    ∀ {c₁ c₂ c₃}, CauseSim R₁ c₁ c₂ → CauseSim R₂ c₂ c₃ → CauseSim (RelComp R₁ R₂) c₁ c₃
  | .die _, c₂, c₃, h₁, h₂ => by simp [CauseSim] at h₁; subst h₁; simpa [CauseSim] using h₂
  | .interrupt _, c₂, c₃, h₁, h₂ => by simp [CauseSim] at h₁; subst h₁; simpa [CauseSim] using h₂
  | .fail _, c₂, c₃, h₁, h₂ => by
      cases c₂ <;> simp [CauseSim] at h₁
      cases c₃ <;> simp [CauseSim] at h₂
      exact ValSim.trans h₁ h₂
  | .combined _ _, c₂, c₃, h₁, h₂ => by
      cases c₂ <;> simp [CauseSim] at h₁
      cases c₃ <;> simp [CauseSim] at h₂
      exact ⟨CauseSim.trans h₁.1 h₂.1, CauseSim.trans h₁.2 h₂.2⟩

theorem OutcomeSim.refl (o : Outcome) : OutcomeSim Eq o o := by
  cases o with
  | fault _ => rfl
  | returned v => cases v <;> (try rfl) <;> exact ValSim.refl _
  | raised c => cases c <;> (try rfl) <;> exact CauseSim.refl _

theorem OutcomeSim.scalar_left {R : ObjId → ObjId → Prop} {o o' : Outcome}
    (hs : IsScalarOutcome o) (h : OutcomeSim R o o') : o = o' := by
  cases o with
  | fault _ => exact h
  | returned v =>
      cases v <;> simp [IsScalarOutcome] at hs
      all_goals exact h
  | raised c =>
      cases c <;> simp [IsScalarOutcome] at hs
      all_goals exact h

theorem OutcomeSim.scalar_right {R : ObjId → ObjId → Prop} {o o' : Outcome}
    (hs : IsScalarOutcome o') (h : OutcomeSim R o o') : o = o' := by
  cases o with
  | fault _ => exact h
  | returned v =>
      cases o' with
      | fault _ => cases v <;> (try exact h) <;> exact False.elim h
      | raised _ => cases v <;> (try exact h) <;> exact False.elim h
      | returned v' =>
          cases v' <;> simp [IsScalarOutcome] at hs
          all_goals (cases v <;> (try exact h) <;> simp [OutcomeSim, ValSim] at h)
  | raised c =>
      cases o' with
      | fault _ => cases c <;> (try exact h) <;> exact False.elim h
      | returned _ => cases c <;> (try exact h) <;> exact False.elim h
      | raised c' =>
          cases c' <;> simp [IsScalarOutcome] at hs
          all_goals (cases c <;> (try exact h) <;> simp [OutcomeSim, CauseSim] at h)

theorem OutcomeSim.trans {R₁ R₂ : ObjId → ObjId → Prop} {o₁ o₂ o₃ : Outcome}
    (h₁ : OutcomeSim R₁ o₁ o₂) (h₂ : OutcomeSim R₂ o₂ o₃) :
    OutcomeSim (RelComp R₁ R₂) o₁ o₃ := by
  by_cases hs : IsScalarOutcome o₁
  · have eq₁ := OutcomeSim.scalar_left hs h₁
    subst eq₁
    have eq₂ := OutcomeSim.scalar_left hs h₂
    subst eq₂
    cases o₁ with
    | fault _ => rfl
    | returned v => cases v <;> simp [IsScalarOutcome] at hs; all_goals rfl
    | raised c => cases c <;> simp [IsScalarOutcome] at hs; all_goals rfl
  · cases o₁ with
    | fault _ => exact False.elim (hs trivial)
    | returned v₁ =>
        cases o₂ with
        | fault _ | raised _ =>
            cases v₁ <;> (try exact False.elim (hs trivial)) <;> exact False.elim h₁
        | returned v₂ =>
            have hv₁ : ValSim R₁ v₁ v₂ := by
              cases v₁ <;> (try exact False.elim (hs trivial)) <;> exact h₁
            cases o₃ with
            | fault f =>
                exact False.elim (by
                  have eq₂ := OutcomeSim.scalar_right (o' := .fault f) trivial h₂
                  cases eq₂)
            | raised c₃ =>
                exact False.elim (by
                  cases v₂ <;> simp [OutcomeSim] at h₂)
            | returned v₃ =>
                have hv₂ : ValSim R₂ v₂ v₃ := by
                  cases v₂ <;> simp [OutcomeSim] at h₂
                  all_goals (try (subst h₂; exact ValSim.refl _))
                  all_goals exact h₂
                have hv₁₃ := ValSim.trans hv₁ hv₂
                cases v₁ <;> (try exact False.elim (hs trivial)) <;> exact hv₁₃
    | raised c₁ =>
        cases o₂ with
        | fault _ | returned _ =>
            cases c₁ <;> (try exact False.elim (hs trivial)) <;> exact False.elim h₁
        | raised c₂ =>
            have hc₁ : CauseSim R₁ c₁ c₂ := by
              cases c₁ <;> (try exact False.elim (hs trivial)) <;> exact h₁
            cases o₃ with
            | fault f =>
                exact False.elim (by
                  have eq₂ := OutcomeSim.scalar_right (o' := .fault f) trivial h₂
                  cases eq₂)
            | returned v₃ =>
                exact False.elim (by
                  cases c₂ <;> simp [OutcomeSim] at h₂)
            | raised c₃ =>
                have hc₂ : CauseSim R₂ c₂ c₃ := by
                  cases c₂ <;> simp [OutcomeSim] at h₂
                  all_goals (try (subst h₂; exact CauseSim.refl _))
                  all_goals exact h₂
                have hc₁₃ := CauseSim.trans hc₁ hc₂
                cases c₁ <;> (try exact False.elim (hs trivial)) <;> exact hc₁₃

theorem OutcomeSim.not_oof_right {R : ObjId → ObjId → Prop} {o o' : Outcome}
    (ho : o ≠ .fault .outOfFuel) (h : OutcomeSim R o o') : o' ≠ .fault .outOfFuel := by
  intro heq
  subst heq
  exact ho (OutcomeSim.scalar_right (o' := .fault .outOfFuel) trivial h)

theorem OutcomeSim.not_oof_left {R : ObjId → ObjId → Prop} {o o' : Outcome}
    (ho' : o' ≠ .fault .outOfFuel) (h : OutcomeSim R o o') : o ≠ .fault .outOfFuel := by
  intro heq
  subst heq
  exact ho' (OutcomeSim.scalar_left (o := .fault .outOfFuel) trivial h).symm

/-- Sufficient-fuel non-`outOfFuel` evaluation with host trace `tr` and outcome `o`. -/
def Evaluates (step : State → StepAction) (oracle : HostOracle) (s : State)
    (tr : List HostEvent) (o : Outcome) : Prop :=
  o ≠ .fault .outOfFuel ∧
  ∃ F s', Run step oracle { s with fuel := F } tr s' ∧ s'.mode = .halted o

/-- Bidirectional fuel-erased simulation between bytecode images `bp` and `bp'`. -/
structure PassSim (bp bp' : BProgram) : Prop where
  sim : ∀ s code args b,
    start bp.shell s code args = some b →
    ∃ b', start bp'.shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepByte bp) oracle b tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte bp') oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte bp') oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepByte bp) oracle b tr o)

theorem PassSim.refl (bp : BProgram) : PassSim bp bp :=
  ⟨fun _ _ _ b hb => ⟨b, hb,
    fun _ _ o hev => ⟨Eq, o, OutcomeSim.refl o, hev⟩,
    fun _ _ o' hev => ⟨Eq, o', OutcomeSim.refl o', hev⟩⟩⟩

theorem PassSim.trans {bp₁ bp₂ bp₃ : BProgram}
    (h₁ : PassSim bp₁ bp₂) (h₂ : PassSim bp₂ bp₃) : PassSim bp₁ bp₃ := by
  refine ⟨fun s code args b₁ hb₁ => ?_⟩
  obtain ⟨b₂, hb₂, hf₁, hbck₁⟩ := h₁.sim s code args b₁ hb₁
  obtain ⟨b₃, hb₃, hf₂, hbck₂⟩ := h₂.sim s code args b₂ hb₂
  refine ⟨b₃, hb₃, ?_, ?_⟩
  · intro oracle tr o₁ hev₁
    obtain ⟨R₁, o₂, ho₁₂, hev₂⟩ := hf₁ oracle tr o₁ hev₁
    obtain ⟨R₂, o₃, ho₂₃, hev₃⟩ := hf₂ oracle tr o₂ hev₂
    exact ⟨RelComp R₁ R₂, o₃, OutcomeSim.trans ho₁₂ ho₂₃, hev₃⟩
  · intro oracle tr o₃ hev₃
    obtain ⟨R₂, o₂, ho₂₃, hev₂⟩ := hbck₂ oracle tr o₃ hev₃
    obtain ⟨R₁, o₁, ho₁₂, hev₁⟩ := hbck₁ oracle tr o₂ hev₂
    exact ⟨RelComp R₁ R₂, o₁, OutcomeSim.trans ho₁₂ ho₂₃, hev₁⟩

/-- On every scalar, fault, `die` defect, or `interrupt` outcome, `PassSim`
reduces to exact `↔` equality of host traces and outcomes. -/
theorem PassSim.scalar_iff {bp bp' : BProgram} (h : PassSim bp bp')
    {s b : State} {code : CodeId} {args : List Val}
    (hb : start bp.shell s code args = some b) :
    ∃ b', start bp'.shell s code args = some b' ∧
      ∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepByte bp) oracle b tr o ↔
         Evaluates (stepByte bp') oracle b' tr o) := by
  obtain ⟨b', hb', hf, hbck⟩ := h.sim s code args b hb
  refine ⟨b', hb', fun oracle tr o hsc => ⟨?_, ?_⟩⟩
  · intro hev
    obtain ⟨R, o', ho, hev'⟩ := hf oracle tr o hev
    exact OutcomeSim.scalar_left hsc ho ▸ hev'
  · intro hev'
    obtain ⟨R, o₀, ho, hev₀⟩ := hbck oracle tr o hev'
    exact OutcomeSim.scalar_right hsc ho ▸ hev₀

theorem start_fuel (prog : Program) (s : State) (code : CodeId) (args : List Val) (F : Nat) :
    start prog { s with fuel := F } code args =
      (start prog s code args).map (fun m => { m with fuel := F }) := by
  unfold start pushCallFrame Program.enterFrame
  cases prog.getFunction code with
  | none => rfl
  | some fn =>
      by_cases h : (fn.params.length != args.length) = true <;> simp [h]

/-- Composes `Flick.Bytecode.translate_correct` (`#980`) with any `PassSim` optimization pass. -/
theorem PassSim.compose_translate {p : Program} {bp bp' : BProgram}
    (htr : translate p = .ok bp) (hsim : PassSim bp bp')
    {s m : State} {code : CodeId} {args : List Val}
    (hm : start p s code args = some m) :
    ∃ b', start bp'.shell s code args = some b' ∧
      (∀ oracle tr o, Evaluates (stepPure p) oracle m tr o →
        ∃ R o', OutcomeSim R o o' ∧ Evaluates (stepByte bp') oracle b' tr o') ∧
      (∀ oracle tr o', Evaluates (stepByte bp') oracle b' tr o' →
        ∃ R o, OutcomeSim R o o' ∧ Evaluates (stepPure p) oracle m tr o) ∧
      (∀ oracle tr o, IsScalarOutcome o →
        (Evaluates (stepPure p) oracle m tr o ↔ Evaluates (stepByte bp') oracle b' tr o)) := by
  obtain ⟨b, hb, _⟩ := translate_correct htr hm
  have hev_iff : ∀ oracle tr o,
      Evaluates (stepPure p) oracle m tr o ↔ Evaluates (stepByte bp) oracle b tr o := by
    intro oracle tr o
    refine and_congr_right fun _ => exists_congr fun F => ?_
    have hmF : start p { s with fuel := F } code args = some { m with fuel := F } := by
      rw [start_fuel, hm]; rfl
    have hbF : start bp.shell { s with fuel := F } code args = some { b with fuel := F } := by
      rw [start_fuel, hb]; rfl
    obtain ⟨bF, hbF', hcorr⟩ := translate_correct htr hmF
    rw [hbF] at hbF'
    injection hbF' with hbEq
    subst hbEq
    exact hcorr oracle tr o
  obtain ⟨b', hb', hf, hbck⟩ := hsim.sim s code args b hb
  refine ⟨b', hb', ?_, ?_, ?_⟩
  · intro oracle tr o hev
    exact hf oracle tr o ((hev_iff oracle tr o).mp hev)
  · intro oracle tr o' hev'
    obtain ⟨R, o, ho, hev⟩ := hbck oracle tr o' hev'
    exact ⟨R, o, ho, (hev_iff oracle tr o).mpr hev⟩
  · intro oracle tr o hsc
    obtain ⟨b'', hb'', hsc_iff⟩ := hsim.scalar_iff hb
    rw [hb'] at hb''
    injection hb'' with hEq
    subst hEq
    exact (hev_iff oracle tr o).trans (hsc_iff oracle tr o hsc)

end Flick.Bytecode
