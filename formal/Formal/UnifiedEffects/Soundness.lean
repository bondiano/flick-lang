import Formal.UnifiedEffects.Preservation
import Formal.UnifiedEffects.Progress

/-!
# Main soundness theorems for unified effects (`#2275` / ERGO-05)

Proves:
- `T1_soundness` — multi-step type and store safety under unified stages
- `T2a_purity` — pure terms (`Stage.pure = Stage.rt none none`) take only `.pure`
  steps, never touch the store, and never raise or hit lazy cycles
- `T2b_rows` — every `.alloc`, `.state`, `.io`, `.root S` step and terminal
  `.raise E` is declared in the stage's rows (`Alloc ⊆ State ⊆ IO`)
- `no_state_in_alloc` / `no_io_in_state` — strict hierarchy isolation
- `T3_value_restriction` and `T3_store_safety` — `Ref.make`/`lazy` require `Alloc`
  and cannot generalize in `letGen`; stores stay well-typed across execution
-/

namespace Flick.UnifiedEffects

variable {G : USig}

/-- Multi-step label predicate: every non-pure step is permitted by stage `φ`. -/
def LabelAllowed (φ : Stage) : ULbl → Prop
  | .pure => True
  | .alloc => φ.svc (.tag .alloc)
  | .state => φ.svc (.tag .state)
  | .io => φ.svc (.tag .io)
  | .root S => φ.svc (.tag (.svc S))

theorem step_label_allowed {roots Ψ l μ e μ' e' t φ}
    (h : UTyp G Ψ [] e t φ) (hs : UStep roots l μ e μ' e') :
    LabelAllowed φ l := by
  have hl := step_label_sound h hs
  cases l with
  | pure => trivial
  | alloc => exact hl.2.1 rfl
  | state => exact hl.2.2.1 rfl
  | io => exact hl.2.2.2.1 rfl
  | root S => exact hl.2.2.2.2 S rfl

/-- Multi-step preservation along any trace, collecting label soundness. -/
theorem steps_preservation {roots rRoot Ψ μ e μ' e' t φ Q}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (hμ : StoreOk G Ψ μ) (h : UTyp G Ψ [] e t φ)
    (hsteps : USteps roots Q μ e μ' e') :
    (∃ Ψ', StoreOk G Ψ' μ' ∧ UTyp G Ψ' [] e' t φ) ∧
    USteps roots (fun l => Q l ∧ LabelAllowed φ l) μ e μ' e' := by
  induction hsteps generalizing Ψ with
  | refl => exact ⟨⟨Ψ, hμ, h⟩, .refl⟩
  | step hs hq _ ih =>
    have hall := step_label_allowed h hs
    obtain ⟨X, hμ₁, h₁⟩ := T1_preservation hrOk hcov hμ h hs
    obtain ⟨hfinal, htr⟩ := ih hμ₁ h₁
    exact ⟨hfinal, .step hs ⟨hq, hall⟩ htr⟩

/-- Empty store satisfies `StoreOk G [] []`. -/
theorem storeOk_nil : StoreOk G [] [] :=
  ⟨rfl, fun _ _ _ h _ => nomatch h⟩

/-- `Stage.pure` vacuously satisfies `RootsCovered` for any `roots` and `rRoot`. -/
theorem rootsCovered_none (roots : URoots) (rRoot : Row) :
    RootsCovered roots rRoot Row.none :=
  fun _ h => h.elim

/-! ## T1: Multi-step type soundness -/

theorem T1_soundness {roots rRoot μ' e e' t φ}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (h : UTyp G [] [] e t φ)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    (∃ Ψ', StoreOk G Ψ' μ' ∧ UTyp G Ψ' [] e' t φ) ∧
    (UVal e' ∨
      (∃ E v, UVal v ∧ e' = .raise E v ∧ φ.err (.tag (.svc E))) ∨
      (∃ l μ'' e'', UStep roots l μ' e' μ'' e'') ∨
      (∃ Ei n e₀, OkE Ei ∧ e' = plugE Ei (.force (.loc n)) ∧ μ'[n]? = some (.lazyRunning e₀))) := by
  obtain ⟨⟨Ψ', hμ', h'⟩, _⟩ := steps_preservation hrOk hcov storeOk_nil h hsteps
  exact ⟨⟨Ψ', hμ', h'⟩, T1_progress hrOk hcov hμ' h'⟩

/-! ## T2a: Purity under unified `a ->{} b = a -> b` -/

theorem pure_step_only {roots Ψ l μ e μ' e' t}
    (h : UTyp G Ψ [] e t Stage.pure) (hs : UStep roots l μ e μ' e') :
    l = .pure ∧ μ' = μ := by
  have hl := step_label_sound h hs
  cases l with
  | pure => exact ⟨rfl, hl.1 rfl⟩
  | alloc => exact False.elim (hl.2.1 rfl)
  | state => exact False.elim (hl.2.2.1 rfl)
  | io => exact False.elim (hl.2.2.2.1 rfl)
  | root S => exact False.elim (hl.2.2.2.2 S rfl)

/-- **T2a (Purity):** Every closed term typed at `Stage.pure` (= `Stage.rt none none`)
evaluates using ONLY `.pure` steps, never mutates or allocates in the store
(`μ' = []`), and never terminates in an uncaught error or lazy cycle — even under
an arbitrary `IO` root runner `roots`. -/
theorem T2a_purity {roots rRoot μ' e e' t}
    (hrOk : RootsOk G rRoot roots)
    (h : UTyp G [] [] e t Stage.pure)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    μ' = [] ∧
    USteps roots (· = .pure) [] e [] e' ∧
    (UVal e' ∨ ∃ e'', UStep roots .pure [] e' [] e'') := by
  have aux : ∀ {Ψ μ e μ' e'}, StoreOk G Ψ μ → UTyp G Ψ [] e t Stage.pure →
      USteps roots (fun _ => True) μ e μ' e' →
      μ' = μ ∧ USteps roots (· = .pure) μ e μ e' ∧ UTyp G Ψ [] e' t Stage.pure := by
    intro Ψ μ e μ' e' hμ he htr
    induction htr with
    | refl => exact ⟨rfl, .refl, he⟩
    | @step _ _ _ _ e₁ _ _ hs _ _ ih =>
      obtain ⟨rfl, rfl⟩ := pure_step_only he hs
      have he₁' : UTyp G Ψ [] e₁ t Stage.pure := by
        cases hs with
        | head _ hh =>
          obtain ⟨_, hrep⟩ := head_preservation_pure (Ψ := Ψ) hh
          exact ctx_refill_pure hrep he
      obtain ⟨rfl, htr', hfinal⟩ := ih hμ he₁'
      exact ⟨rfl, .step hs rfl htr', hfinal⟩
  obtain ⟨rfl, htr, hfinal⟩ := aux storeOk_nil h hsteps
  refine ⟨rfl, htr, ?_⟩
  rcases T1_progress hrOk (rootsCovered_none roots rRoot) storeOk_nil hfinal with
    hv | ⟨_, _, _, _, herr⟩ | ⟨l, μ'', e'', hs⟩ | ⟨_, _, _, _, _, hrun⟩
  · exact .inl hv
  · exact False.elim herr
  · obtain ⟨rfl, rfl⟩ := pure_step_only hfinal hs
    exact .inr ⟨e'', hs⟩
  · simp at hrun

/-! ## T2b: Row soundness and `Alloc ⊆ State ⊆ IO` isolation -/

/-- **T2b (Row soundness):** every step along any run is permitted by `φ.svc`,
and any terminal uncaught error is declared in `φ.err`. -/
theorem T2b_rows {roots rRoot μ' e e' t φ}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (h : UTyp G [] [] e t φ)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    USteps roots (LabelAllowed φ) [] e μ' e' ∧
    (∀ E v, e' = .raise E v → φ.err (.tag (.svc E))) := by
  obtain ⟨⟨Ψ', _, h'⟩, htr⟩ := steps_preservation hrOk hcov storeOk_nil h hsteps
  have liftTr : ∀ {μ₁ e₁ μ₂ e₂},
      USteps roots (fun l => True ∧ LabelAllowed φ l) μ₁ e₁ μ₂ e₂ →
      USteps roots (LabelAllowed φ) μ₁ e₁ μ₂ e₂ := by
    intro μ₁ e₁ μ₂ e₂ hq
    induction hq with
    | refl => exact .refl
    | step hs hqa _ ih => exact .step hs hqa.2 ih
  refine ⟨liftTr htr, fun E v heq => ?_⟩
  subst heq
  obtain ⟨_, _, _, her⟩ := inv_raise h'
  exact her _ rfl

/-- An `{Alloc}` computation can only take `.pure` or `.alloc` steps (never `.state`,
`.io`, or `.root S`). -/
theorem no_state_in_alloc {roots rRoot μ' e e' t}
    (hrOk : RootsOk G rRoot roots)
    (h : UTyp G [] [] e t ⟨Row.alloc, Row.none⟩)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    USteps roots (fun l => l = .pure ∨ l = .alloc) [] e μ' e' := by
  have hcov : RootsCovered roots rRoot Row.alloc := fun _ hs => nomatch hs
  obtain ⟨htr, _⟩ := T2b_rows hrOk hcov h hsteps
  have shrink : ∀ {μ₁ e₁ μ₂ e₂},
      USteps roots (LabelAllowed ⟨Row.alloc, Row.none⟩) μ₁ e₁ μ₂ e₂ →
      USteps roots (fun l => l = .pure ∨ l = .alloc) μ₁ e₁ μ₂ e₂ := by
    intro μ₁ e₁ μ₂ e₂ hq
    induction hq with
    | refl => exact .refl
    | @step l _ _ _ _ _ _ hs hl _ ih =>
      refine .step hs ?_ ih
      cases l with
      | pure => exact .inl rfl
      | alloc => exact .inr rfl
      | state => cases hl
      | io => cases hl
      | root S => cases hl
  exact shrink htr

/-- A `{State}` computation can take `.pure`, `.alloc`, or `.state` steps, but
never `.io` or `.root S`. -/
theorem no_io_in_state {roots rRoot μ' e e' t}
    (hrOk : RootsOk G rRoot roots)
    (h : UTyp G [] [] e t ⟨Row.state, Row.none⟩)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    USteps roots (fun l => l = .pure ∨ l = .alloc ∨ l = .state) [] e μ' e' := by
  have hcov : RootsCovered roots rRoot Row.state := fun _ hs => by rcases hs with h | h <;> cases h
  obtain ⟨htr, _⟩ := T2b_rows hrOk hcov h hsteps
  have shrink : ∀ {μ₁ e₁ μ₂ e₂},
      USteps roots (LabelAllowed ⟨Row.state, Row.none⟩) μ₁ e₁ μ₂ e₂ →
      USteps roots (fun l => l = .pure ∨ l = .alloc ∨ l = .state) μ₁ e₁ μ₂ e₂ := by
    intro μ₁ e₁ μ₂ e₂ hq
    induction hq with
    | refl => exact .refl
    | @step l _ _ _ _ _ _ hs hl _ ih =>
      refine .step hs ?_ ih
      cases l with
      | pure => exact .inl rfl
      | alloc => exact .inr (.inl rfl)
      | state => exact .inr (.inr rfl)
      | io => rcases hl with h | h <;> cases h
      | root S => rcases hl with h | h <;> cases h
  exact shrink htr

/-! ## T3: Value restriction & store safety -/

theorem refMake_not_pure {Ψ Γ e t} : ¬ UTyp G Ψ Γ (.refMake e) t Stage.pure := by
  intro h; obtain ⟨_, _, _, ha⟩ := inv_refMake h; exact ha _ rfl

theorem refGet_not_pure {Ψ Γ e t} : ¬ UTyp G Ψ Γ (.refGet e) t Stage.pure := by
  intro h; obtain ⟨_, _, _, hs⟩ := inv_refGet h; exact hs _ (.inr rfl)

theorem refSet_not_pure {Ψ Γ r v t} : ¬ UTyp G Ψ Γ (.refSet r v) t Stage.pure := by
  intro h; obtain ⟨_, _, _, _, hs⟩ := inv_refSet h; exact hs _ (.inr rfl)

theorem lazy_not_pure {Ψ Γ e t} : ¬ UTyp G Ψ Γ (.lazy e) t Stage.pure := by
  intro h; obtain ⟨_, _, _, _, _, ha⟩ := inv_lazy h; exact ha _ rfl

theorem force_not_pure {Ψ Γ e t} : ¬ UTyp G Ψ Γ (.force e) t Stage.pure := by
  intro h; obtain ⟨_, _, _, _, _, hs, _⟩ := inv_force h; exact hs _ (.inr rfl)

theorem hostOp_not_pure {Ψ Γ e t} : ¬ UTyp G Ψ Γ (.hostOp e) t Stage.pure := by
  intro h; obtain ⟨_, _, hio⟩ := inv_hostOp h; exact hio _ (.inr (.inr rfl))

/-- **T3 (Value restriction & store safety):** neither `Ref.make` nor `lazy` can
generalize in `letGen` (they require `Alloc`), and every reachable store stays
well-typed. -/
theorem T3_value_restriction {Ψ Γ e b t φ} :
    (¬ UTyp G Ψ Γ (.letGen (.refMake e) b) t φ) ∧
    (¬ UTyp G Ψ Γ (.letGen (.lazy e) b) t φ) :=
  ⟨fun h => by obtain ⟨_, he, _⟩ := inv_letGen h; exact refMake_not_pure (he UTy.tvar Row.var),
   fun h => by obtain ⟨_, he, _⟩ := inv_letGen h; exact lazy_not_pure (he UTy.tvar Row.var)⟩

theorem T3_store_safety {roots rRoot μ' e e' t φ}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (h : UTyp G [] [] e t φ)
    (hsteps : USteps roots (fun _ => True) [] e μ' e') :
    ∃ Ψ', StoreOk G Ψ' μ' := by
  obtain ⟨⟨Ψ', hμ', _⟩, _⟩ := steps_preservation hrOk hcov storeOk_nil h hsteps
  exact ⟨Ψ', hμ'⟩

end Flick.UnifiedEffects
