import Formal.Equiv.Inv

/-!
# Contextual equivalence: inversion of functions at `top`

A function at `top` is related to an expansion, some times, of a function of the same former
(`Sim.etaC`): the pairs of eta stand where functions do. One lemma per former of a function.
-/

namespace Flick.Equiv

variable {W : World}

/-- **A λ at `top`**: an expansion, some times, of a λ with a related body, or the left λ is itself
an expansion related to the right side by eta. -/
theorem Sim.inv_lam_gen {x : Pos} {a r₂ : Tm} (h : Sim W x a r₂) {b : Tm} (ha : a = .lam b)
    (hx : x = .top ∨ ((∃ j, r₂ = .var j) ∨ Value r₂)) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k g, r₂ = etaN k g ∧ (0 < k → W.B ∧ W.E) ∧
      ((∃ b', g = .lam b' ∧ Sim W .any b b' ∧ b'.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ f, b = .app (f.rename (· + 1)) (.var 0) ∧ ((∃ j, f = .var j) ∨ Value f) ∧
         ((∃ j, g = .var j) ∨ Value g) ∧ Sim W .any f g ∧ g.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ b₀ a₀ c', b = .app ((Tm.app (.lam (.lam b₀)) a₀).rename (· + 1)) (.var 0) ∧
         ((∃ j, a₀ = .var j) ∨ Value a₀) ∧ g = .lam c' ∧ Sim W .any (b₀.subst (liftS 1 (inst [a₀]))) c' ∧
         c'.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ b₀ a₀, g = .lam (.app ((Tm.app (.lam (.lam b₀)) a₀).rename (· + 1)) (.var 0)) ∧
         ((∃ j, a₀ = .var j) ∨ Value a₀) ∧ Sim W .any b (b₀.subst (liftS 1 (inst [a₀]))) ∧
         b₀.NoIns ∧ a₀.NoIns)) := by
  induction h with
  | lam hb hn => cases ha; exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)), .inl ⟨_, rfl, hb, hn⟩⟩
  | etaA hB hE hbe hf hf' hs hn =>
    cases ha; exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)), .inr (.inl ⟨hB, hE, _, hbe, hf, hf', hs, hn⟩)⟩
  | etaRA hB hE hva hf hl hs hn =>
    cases ha; subst hf hl
    exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)), .inr (.inr (.inl ⟨hB, hE, _, _, _, rfl, hva, rfl, hs, hn⟩))⟩
  | etaRC hB hE hva hf hr hs hb hn =>
    cases ha; subst hf hr
    exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)), .inr (.inr (.inr ⟨hB, hE, _, _, rfl, hva, hs, hb, hn⟩))⟩
  | etaC hB hE hbe _ hf' _ _ ih =>
    subst hbe
    obtain ⟨k, g, rfl, -, hg⟩ := ih ha (.inr hf') (fun _ _ => vov_notPend hf')
    exact ⟨k + 1, g, rfl, fun _ => ⟨hB, hE⟩, hg⟩
  | bornS _ _ _ hs => subst ha; rcases hs with h | h | h | h | h <;> cases h
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | _ =>
    first
      | (cases ha; done)
      | (rcases hx with hx | hv <;> first | (cases hx; done) | (subst hx; contradiction) | vov_absurd)

theorem Sim.inv_lam {b : Tm} {r₂ : Tm} (h : Sim W .top (.lam b) r₂) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k g, r₂ = etaN k g ∧ (0 < k → W.B ∧ W.E) ∧
      ((∃ b', g = .lam b' ∧ Sim W .any b b' ∧ b'.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ f, b = .app (f.rename (· + 1)) (.var 0) ∧ ((∃ j, f = .var j) ∨ Value f) ∧
         ((∃ j, g = .var j) ∨ Value g) ∧ Sim W .any f g ∧ g.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ b₀ a₀ c', b = .app ((Tm.app (.lam (.lam b₀)) a₀).rename (· + 1)) (.var 0) ∧
         ((∃ j, a₀ = .var j) ∨ Value a₀) ∧ g = .lam c' ∧ Sim W .any (b₀.subst (liftS 1 (inst [a₀]))) c' ∧
         c'.NoIns) ∨
       (W.B ∧ W.E ∧ ∃ b₀ a₀, g = .lam (.app ((Tm.app (.lam (.lam b₀)) a₀).rename (· + 1)) (.var 0)) ∧
         ((∃ j, a₀ = .var j) ∨ Value a₀) ∧ Sim W .any b (b₀.subst (liftS 1 (inst [a₀]))) ∧
         b₀.NoIns ∧ a₀.NoIns)) :=
  h.inv_lam_gen rfl (.inl rfl) hng

/-- **An application at `top`**, a value perhaps: an expansion, some times, of a congruent one. -/
theorem Sim.inv_appV_gen {x : Pos} {t r₂ : Tm} (h : Sim W x t r₂) {f a : Tm} (ht : t = .app f a)
    (hx : x = .top ∨ (Value t ∧ ((∃ j, r₂ = .var j) ∨ Value r₂))) (hng : W.B → W.E → ¬ r₂.Pend)
    (hnl : ∀ b, f ≠ .lam (.lam b) := by intro _ h; cases h) :
    ∃ k f' a', r₂ = etaN k (.app f' a') ∧ (0 < k → W.B ∧ W.E) ∧
      Sim W .top f f' ∧ Sim W .top a a' ∧ (((∃ j, r₂ = .var j) ∨ Value r₂) → Value (.app f' a')) := by
  induction h with
  | @app _ f₀ f₀' a₀ a₀' _ h₁ h₂ =>
    obtain ⟨rfl, rfl⟩ := Tm.app.inj ht
    have hval : ((∃ j, Tm.app f₀' a₀' = .var j) ∨ Value (Tm.app f₀' a₀')) → Value (.app f₀' a₀') :=
      fun h => vov_value h (fun _ h => by cases h)
    rcases hx with rfl | ⟨hv, hv'⟩
    · exact ⟨0, _, _, rfl, (absurd · (Nat.lt_irrefl 0)), h₁, h₂, hval⟩
    · have hv'' := app_value_parts (hval hv')
      exact ⟨0, _, _, rfl, (absurd · (Nat.lt_irrefl 0)),
        h₁.value_any (app_value_parts hv).1 hv''.1 _, h₂.value_any (app_value_parts hv).2 hv''.2 _,
        hval⟩
  | etaC hB hE hbe hf hf' _ _ ih =>
    subst hbe
    have hv := vov_value hf (fun _ h => by rw [ht] at h; cases h)
    obtain ⟨k, f', a', rfl, -, h₁, h₂, hval⟩ := ih ht (.inr ⟨hv, hf'⟩) (fun _ _ => vov_notPend hf')
    exact ⟨k + 1, f', a', rfl, fun _ => ⟨hB, hE⟩, h₁, h₂, fun _ => hval hf'⟩
  | appK hs _ _ =>
    rcases hx with hx | ⟨hv, -⟩
    · cases hx
    · cases ht; cases hv with
      | ctorApp hf => exact (hs.not_value hf).elim
      | constApp => simp [Tm.Spine] at hs
  | @appV f₀ f₀' a₀ a₀' _ _ h₁ h₂ =>
    rcases hx with hx | ⟨hv, hv'⟩
    · cases hx
    · obtain ⟨rfl, rfl⟩ := Tm.app.inj ht
      have hval : ((∃ j, Tm.app f₀' a₀' = .var j) ∨ Value (Tm.app f₀' a₀')) → Value (.app f₀' a₀') :=
        fun h => vov_value h (fun _ h => by cases h)
      have hv'' := app_value_parts (hval hv')
      exact ⟨0, _, _, rfl, (absurd · (Nat.lt_irrefl 0)),
        h₁.value_any (app_value_parts hv).1 hv''.1 _, h₂.value_any (app_value_parts hv).2 hv''.2 _,
        hval⟩
  | bornS _ _ _ hs => subst ht; rcases hs with h | h | h | h | h <;> cases h
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | betaA => cases ht; exact (hnl _ rfl).elim
  | _ =>
    first
      | (cases ht; done)
      | (rcases hx with hx | ⟨_, hv⟩ <;> first | (cases hx; done) | (subst hx; contradiction) | vov_absurd)

/-- **An application at `top`**: an expansion, some times, of a congruent one, which is a value when
the right side is. -/
theorem Sim.inv_appV {f a r₂ : Tm} (h : Sim W .top (.app f a) r₂) (hng : W.B → W.E → ¬ r₂.Pend)
    (hnl : ∀ b, f ≠ .lam (.lam b) := by intro _ h; cases h) :
    ∃ k f' a', r₂ = etaN k (.app f' a') ∧ (0 < k → W.B ∧ W.E) ∧
      Sim W .top f f' ∧ Sim W .top a a' ∧ (Value r₂ → Value (.app f' a')) :=
  let ⟨k, f', a', h₁, h₂, h₃, h₄, h₅⟩ := h.inv_appV_gen rfl (.inl rfl) hng hnl
  ⟨k, f', a', h₁, h₂, h₃, h₄, fun hv => h₅ (.inr hv)⟩

/-- **A recursive function at `top`**: an expansion, some times, of a congruent one, or of the
loops of O4. -/
theorem Sim.inv_fix_gen {x : Pos} {t r₂ : Tm} (h : Sim W x t r₂) {f : Tm} (ht : t = .fix f)
    (hx : x = .top ∨ ((∃ j, r₂ = .var j) ∨ Value r₂)) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k g, r₂ = etaN k g ∧ (0 < k → W.B ∧ W.E) ∧
    ((∃ f', g = (.fix f') ∧ Sim W .any f f' ∧ f'.NoIns) ∨
    (∃ l' e e' b b', W.B ∧ f = .let_ (.lazy (e.rename (· + 2))) b ∧
      g = .fix (b'.subst (inst [.loc l'])) ∧ W.HR l' e' ∧ e.Closed ∧ PureEval W.R e ∧
      Sim W .any e e' ∧ Sim W .any b b' ∧ b'.NoIns) ∨
    (∃ l e e' b b', W.B ∧ f = b.subst (inst [.loc l]) ∧
      g = .fix (.let_ (.lazy (e'.rename (· + 2))) b') ∧ W.HL l e ∧ e'.Closed ∧ PureEval W.R e' ∧
      Sim W .any e e' ∧ Sim W .any b b' ∧ e'.NoIns ∧ b'.NoIns)) := by
  induction h with
  | fix _ _ => cases ht; exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)), .inl ⟨_, rfl, ‹_›, ‹_›⟩⟩
  | o4Fix1 _ _ hf hf' _ _ _ _ _ =>
    cases ht; subst hf hf'
    exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)),
      .inr (.inl ⟨_, _, _, _, _, ‹_›, rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)⟩
  | o4Fix2 _ _ hf hf' _ _ _ _ _ _ =>
    cases ht; subst hf hf'
    exact ⟨0, _, rfl, (absurd · (Nat.lt_irrefl 0)),
      .inr (.inr ⟨_, _, _, _, _, ‹_›, rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)⟩
  | etaC hB hE hbe _ hf' _ _ ih =>
    subst hbe
    obtain ⟨k, g, rfl, -, hg⟩ := ih ht (.inr hf') (fun _ _ => vov_notPend hf')
    exact ⟨k + 1, g, rfl, fun _ => ⟨hB, hE⟩, hg⟩
  | bornS _ _ _ hs => subst ht; rcases hs with h | h | h | h | h <;> cases h
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | _ =>
    first
      | (cases ht; done)
      | (rcases hx with hx | hv <;> first | (cases hx; done) | (subst hx; contradiction) | vov_absurd)

theorem Sim.inv_fix {f : Tm} {r₂ : Tm} (h : Sim W .top (.fix f) r₂) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k g, r₂ = etaN k g ∧ (0 < k → W.B ∧ W.E) ∧
    ((∃ f', g = (.fix f') ∧ Sim W .any f f' ∧ f'.NoIns) ∨
    (∃ l' e e' b b', W.B ∧ f = .let_ (.lazy (e.rename (· + 2))) b ∧
      g = .fix (b'.subst (inst [.loc l'])) ∧ W.HR l' e' ∧ e.Closed ∧ PureEval W.R e ∧
      Sim W .any e e' ∧ Sim W .any b b' ∧ b'.NoIns) ∨
    (∃ l e e' b b', W.B ∧ f = b.subst (inst [.loc l]) ∧
      g = .fix (.let_ (.lazy (e'.rename (· + 2))) b') ∧ W.HL l e ∧ e'.Closed ∧ PureEval W.R e' ∧
      Sim W .any e e' ∧ Sim W .any b b' ∧ e'.NoIns ∧ b'.NoIns)) :=
  h.inv_fix_gen rfl (.inl rfl) hng

theorem Sim.inv_kont_gen {x : Pos} {t r₂ : Tm} (h : Sim W x t r₂) {p ℓ : Nat} (ht : t = .kont p ℓ)
    (hx : x = .top ∨ ((∃ j, r₂ = .var j) ∨ Value r₂)) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ n ℓ' k, r₂ = etaN n (.kont p ℓ') ∧ (0 < n → W.B ∧ W.E) ∧ W.L ℓ ℓ' k := by
  induction h with
  | kont hl => cases ht; exact ⟨0, _, _, rfl, (absurd · (Nat.lt_irrefl 0)), hl⟩
  | etaC hB hE hbe _ hf' _ _ ih =>
    subst hbe
    obtain ⟨n, ℓ', k, rfl, -, hl⟩ := ih ht (.inr hf') (fun _ _ => vov_notPend hf')
    exact ⟨n + 1, ℓ', k, rfl, fun _ => ⟨hB, hE⟩, hl⟩
  | bornS _ _ _ hs => subst ht; rcases hs with h | h | h | h | h <;> cases h
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | _ =>
    first
      | (cases ht; done)
      | (rcases hx with hx | hv <;> first | (cases hx; done) | (subst hx; contradiction) | vov_absurd)

theorem Sim.inv_kont {p : Nat} {ℓ : Nat} {r₂ : Tm} (h : Sim W .top (.kont p ℓ) r₂) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ n ℓ' k, r₂ = etaN n (.kont p ℓ') ∧ (0 < n → W.B ∧ W.E) ∧ W.L ℓ ℓ' k :=
  h.inv_kont_gen rfl (.inl rfl) hng

theorem Sim.inv_const {c : Const} {r₂ : Tm} (h : Sim W .top (.const c) r₂) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k, r₂ = etaN k (.const c) ∧ (0 < k → W.B ∧ W.E) := by
  generalize hx : Pos.top = x at h
  cases h with
  | const => exact ⟨0, rfl, (absurd · (Nat.lt_irrefl 0))⟩
  | etaC hB hE hbe _ hf' hs _ =>
    subst hbe
    obtain ⟨k, rfl, -⟩ := hs.const_eta rfl hf'
    exact ⟨k + 1, rfl, fun _ => ⟨hB, hE⟩⟩
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | _ => first | (cases hx; done) | vov_absurd | (subst hx; contradiction)

theorem Sim.inv_ctor {K : Name} {r₂ : Tm} (h : Sim W .top (.ctor K) r₂) (hng : W.B → W.E → ¬ r₂.Pend) :
    ∃ k, r₂ = etaN k (.ctor K) ∧ (0 < k → W.B ∧ W.E) := by
  generalize hx : Pos.top = x at h
  cases h with
  | ctor => exact ⟨0, rfl, (absurd · (Nat.lt_irrefl 0))⟩
  | etaC hB hE hbe _ hf' hs _ =>
    subst hbe
    obtain ⟨k, rfl, -⟩ := hs.ctor_eta rfl hf'
    exact ⟨k + 1, rfl, fun _ => ⟨hB, hE⟩⟩
  | globC hB hE | betaC hB hE | projC hB hE => exact (hng hB hE trivial).elim
  | _ => first | (cases hx; done) | vov_absurd | (subst hx; contradiction)

end Flick.Equiv
