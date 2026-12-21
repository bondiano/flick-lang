import Formal.Subst
import Formal.SchemeOps

/-!
# What a term holds (regions.md §2.1, §2.3, §5.2)

`e.Has` is what a term writes down: a run-time region (in `cap π`, `own π`,
`inside π e`), a location, a run-time form, the `inside` form of a region. `e.Free i` is a
free variable.
`held Ψ Γ e` is what a term holds: `⌈Γ(y)⌉` of each free `y`, the run-time regions
written in `e` and `⌈Ψ(ℓ)⌉` of each location. Typing by use bounds none of it.
-/

namespace Flick

/-- A place in a term that reaches something. -/
inductive Site
  | rgn (p : Nat)
  | loc (l : Nat)
  | ins
  | frame (p : Nat)
  /-- A kept handler: only a child or a finalizer has one. -/
  | kept

def Tm.Has : Tm → Site → Prop
  | .var _, _ => False
  | .lam b, s => b.Has s
  | .app f a, s => f.Has s ∨ a.Has s
  | .let_ e b, s => e.Has s ∨ b.Has s
  | .letrec f b, s => f.Has s ∨ b.Has s
  | .fix f, s => f.Has s
  | .lit _, _ => False
  | .loc l, s => s = .loc l
  | .const _, _ => False
  | .ctor _, _ => False
  | .rnil, _ => False
  | .rcons _ e r, s => e.Has s ∨ r.Has s
  | .proj e _, s => e.Has s
  | .update e _ e', s => e.Has s ∨ e'.Has s
  | .match_ e al, s => e.Has s ∨ al.Has s
  | .anil, _ => False
  | .acons _ b r, s => b.Has s ∨ r.Has s
  | .aguard _ g b r, s => g.Has s ∨ b.Has s ∨ r.Has s
  | .todo, _ => False
  | .task e, s => e.Has s
  | .await e, s => e.Has s
  | .lazy e, s => e.Has s
  | .force e, s => e.Has s
  | .raise e, s => e.Has s
  | .try_ e al, s => e.Has s ∨ al.Has s
  | .handle v al, s => v.Has s ∨ al.Has s
  | .scope e, s => e.Has s
  | .inside p e, s => s = .rgn p ∨ s = .ins ∨ s = .frame p ∨ e.Has s
  | .cap p, s => s = .rgn p
  | .own p, s => s = .rgn p
  | .drec _ r, s => r.Has s
  | .glob _, _ => False
  | .hdl _ al r e, s => al.Has s ∨ r.Has s ∨ e.Has s
  | .hwith p _ _ al r e, s => s = .ins ∨ s = .rgn p ∨ al.Has s ∨ r.Has s ∨ e.Has s
  | .hctl p _ _ _ _ al r a k, s => s = .ins ∨ s = .rgn p ∨ al.Has s ∨ r.Has s ∨ a.Has s ∨ k.Has s
  | .hres p _ a b, s => s = .ins ∨ s = .rgn p ∨ a.Has s ∨ b.Has s
  | .hdone p a, s => s = .ins ∨ s = .rgn p ∨ a.Has s
  | .unw p _ a, s => s = .ins ∨ s = .rgn p ∨ a.Has s
  -- a value, as `cap p`: closures and data may hold `resume`
  | .kont p _, s => s = .rgn p
  -- a run-time form: only where a body or an arm a handler parks evaluates
  | .hole p, s => s = .ins ∨ s = .rgn p
  | .hkeep q _ _ al e, s => s = .ins ∨ s = .rgn q ∨ al.Has s ∨ e.Has s ∨ s = .kept
  | .hkarm q _ _ al a k, s => s = .ins ∨ s = .rgn q ∨ al.Has s ∨ a.Has s ∨ k.Has s ∨ s = .kept
  | .settle _ e, s => e.Has s

/-- No `inside` form: values and unevaluated code. -/
def Tm.NoIns (e : Tm) : Prop := ¬ e.Has .ins

/-- `i` occurs free in `e`. -/
def Tm.Free : Tm → Nat → Prop
  | .var i, j => i = j
  | .lam b, j => b.Free (j + 1)
  | .app f a, j => f.Free j ∨ a.Free j
  | .let_ e b, j => e.Free j ∨ b.Free (j + 1)
  | .letrec f b, j => f.Free (j + 2) ∨ b.Free (j + 1)
  | .fix f, j => f.Free (j + 2)
  | .rcons _ e r, j => e.Free j ∨ r.Free j
  | .proj e _, j => e.Free j
  | .update e _ e', j => e.Free j ∨ e'.Free j
  | .match_ e al, j => e.Free j ∨ al.Free j
  | .acons p b r, j => b.Free (j + p.binds) ∨ r.Free j
  | .aguard p g b r, j => g.Free (j + p.binds) ∨ b.Free (j + p.binds) ∨ r.Free j
  | .task e, j => e.Free j
  | .await e, j => e.Free j
  | .lazy e, j => e.Free j
  | .force e, j => e.Free j
  | .raise e, j => e.Free j
  | .try_ e al, j => e.Free j ∨ al.Free j
  | .handle v al, j => v.Free j ∨ al.Free j
  | .scope e, j => e.Free (j + 1)
  | .inside _ e, j => e.Free j
  | .drec _ r, j => r.Free j
  | .hdl _ al r e, j => al.Free j ∨ r.Free j ∨ e.Free j
  | .hwith _ _ _ al r e, j => al.Free j ∨ r.Free j ∨ e.Free j
  | .hctl _ _ _ _ _ al r a k, j => al.Free j ∨ r.Free j ∨ a.Free j ∨ k.Free j
  | .hres _ _ a b, j => a.Free j ∨ b.Free j
  | .hdone _ a, j => a.Free j
  | .unw _ _ a, j => a.Free j
  | .hkeep _ _ _ al e, j => al.Free j ∨ e.Free j
  | .hkarm _ _ _ al a k, j => al.Free j ∨ a.Free j ∨ k.Free j
  | .settle _ e, j => e.Free j
  | _, _ => False

theorem Tm.has_rename (ξ : Nat → Nat) (e : Tm) (s : Site) : (e.rename ξ).Has s ↔ e.Has s := by
  induction e generalizing ξ <;> simp_all [Tm.rename, Tm.Has]

theorem liftR_eq {n : Nat} {ξ : Nat → Nat} {i j : Nat} (h : liftR n ξ i = j + n) :
    n ≤ i ∧ ξ (i - n) = j := by
  unfold liftR at h
  split at h <;> omega

/-- The step of `Scope.run` writes nothing new. -/
theorem Tm.has_scopeRun {f : Tm} {ξ : Nat → Nat} {s : Site}
    (h : (Tm.scope (.app (f.rename ξ) (.var 0))).Has s) : (Tm.app (.const .scopeRun) f).Has s := by
  simpa [Tm.Has, Tm.has_rename] using h

theorem Tm.has_useLease {v f : Tm} {ξ : Nat → Nat} {s : Site}
    (h : (Tm.scope (.app (f.rename ξ) (Tm.lease (.var 0) (v.rename ξ)))).Has s) :
    (Tm.app (.app (.const .useLease) v) f).Has s := by
  simp only [Tm.Has, Tm.has_rename] at h ⊢; grind

theorem Tm.has_scopeRun' {f : Tm} {ξ : Nat → Nat} {s : Site}
    (h : (Tm.scope (.app (f.rename ξ) (.var 0))).Has s) : f.Has s := by
  simpa [Tm.Has, Tm.has_rename] using h

theorem free_rename_bind {n : Nat} {b : Tm} {ξ : Nat → Nat} {j : Nat}
    (ih : ∀ j, (b.rename (liftR n ξ)).Free j → ∃ i, b.Free i ∧ liftR n ξ i = j)
    (h : (b.rename (liftR n ξ)).Free (j + n)) : ∃ i, b.Free (i + n) ∧ ξ i = j := by
  obtain ⟨i, hi, he⟩ := ih _ h
  obtain ⟨hn, he'⟩ := liftR_eq he
  exact ⟨i - n, by rwa [Nat.sub_add_cancel hn], he'⟩

theorem Tm.free_rename (ξ : Nat → Nat) :
    ∀ (e : Tm) (j : Nat), (e.rename ξ).Free j → ∃ i, e.Free i ∧ ξ i = j := by
  intro e
  induction e generalizing ξ with
  | var i => intro j h; exact ⟨i, rfl, h⟩
  | lam b ih => intro j h; exact free_rename_bind (ih _) h
  | let_ e b ih₁ ih₂ =>
    intro j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ ξ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₂ _) h; exact ⟨i, .inr hi, he⟩
  | letrec f b ih₁ ih₂ =>
    intro j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₁ _) h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₂ _) h; exact ⟨i, .inr hi, he⟩
  | fix f ih => intro j h; exact free_rename_bind (ih _) h
  | scope e ih => intro j h; exact free_rename_bind (ih _) h
  | acons p b r ih₁ ih₂ =>
    intro j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₁ _) h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ ξ j h; exact ⟨i, .inr hi, he⟩
  | aguard p g b r ih₁ ih₂ ih₃ =>
    intro j h
    rcases h with h | h | h
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₁ _) h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := free_rename_bind (ih₂ _) h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ ξ j h; exact ⟨i, .inr (.inr hi), he⟩
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ =>
    intro j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ ξ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ ξ j h; exact ⟨i, .inr hi, he⟩
  | proj _ _ ih | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih | inside _ _ ih
  | drec _ _ ih =>
    intro j h; exact ih ξ j h
  | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    intro j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ ξ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ ξ j h; exact ⟨i, .inr hi, he⟩
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro j h
    rcases h with h | h | h
    · obtain ⟨i, hi, he⟩ := ih₁ ξ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ ξ j h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ ξ j h; exact ⟨i, .inr (.inr hi), he⟩
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro j h
    rcases h with h | h | h | h
    · obtain ⟨i, hi, he⟩ := ih₁ ξ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ ξ j h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ ξ j h; exact ⟨i, .inr (.inr (.inl hi)), he⟩
    · obtain ⟨i, hi, he⟩ := ih₄ ξ j h; exact ⟨i, .inr (.inr (.inr hi)), he⟩
  | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih => intro j h; exact ih ξ j h
  | _ => intro j h; exact h.elim

theorem liftS_free {n : Nat} {σ : Nat → Tm} {i j : Nat} (h : (liftS n σ i).Free (j + n)) :
    n ≤ i ∧ (σ (i - n)).Free j := by
  unfold liftS at h
  split at h
  · simp [Tm.Free] at h; omega
  · obtain ⟨m, hm, he⟩ := Tm.free_rename _ _ _ h
    refine ⟨by omega, ?_⟩
    have : m = j := by omega
    rwa [← this]

theorem liftS_has {n : Nat} {σ : Nat → Tm} {i : Nat} {s : Site} (h : (liftS n σ i).Has s) :
    n ≤ i ∧ (σ (i - n)).Has s := by
  unfold liftS at h
  split at h
  · simp [Tm.Has] at h
  · exact ⟨by omega, (Tm.has_rename _ _ _).mp h⟩

theorem Tm.free_subst :
    ∀ (e : Tm) (σ : Nat → Tm) (j : Nat), (e.subst σ).Free j → ∃ i, e.Free i ∧ (σ i).Free j := by
  have bind : ∀ {n : Nat} {b : Tm} {σ : Nat → Tm} {j : Nat},
      (∀ σ' j, (b.subst σ').Free j → ∃ i, b.Free i ∧ (σ' i).Free j) →
      (b.subst (liftS n σ)).Free (j + n) → ∃ i, b.Free (i + n) ∧ (σ i).Free j := by
    intro n b σ j ih h
    obtain ⟨i, hi, he⟩ := ih _ _ h
    obtain ⟨hn, he'⟩ := liftS_free he
    exact ⟨i - n, by rwa [Nat.sub_add_cancel hn], he'⟩
  intro e
  induction e with
  | var i => intro σ j h; exact ⟨i, rfl, h⟩
  | lam b ih => intro σ j h; exact bind ih h
  | let_ e b ih₁ ih₂ =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ σ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := bind ih₂ h; exact ⟨i, .inr hi, he⟩
  | letrec f b ih₁ ih₂ =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := bind ih₁ h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := bind ih₂ h; exact ⟨i, .inr hi, he⟩
  | fix f ih => intro σ j h; exact bind ih h
  | scope e ih => intro σ j h; exact bind ih h
  | acons p b r ih₁ ih₂ =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := bind ih₁ h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ σ j h; exact ⟨i, .inr hi, he⟩
  | aguard p g b r ih₁ ih₂ ih₃ =>
    intro σ j h
    rcases h with h | h | h
    · obtain ⟨i, hi, he⟩ := bind ih₁ h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := bind ih₂ h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ σ j h; exact ⟨i, .inr (.inr hi), he⟩
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ σ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ σ j h; exact ⟨i, .inr hi, he⟩
  | proj _ _ ih | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih | inside _ _ ih
  | drec _ _ ih =>
    intro σ j h; exact ih σ j h
  | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    intro σ j h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := ih₁ σ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ σ j h; exact ⟨i, .inr hi, he⟩
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro σ j h
    rcases h with h | h | h
    · obtain ⟨i, hi, he⟩ := ih₁ σ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ σ j h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ σ j h; exact ⟨i, .inr (.inr hi), he⟩
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro σ j h
    rcases h with h | h | h | h
    · obtain ⟨i, hi, he⟩ := ih₁ σ j h; exact ⟨i, .inl hi, he⟩
    · obtain ⟨i, hi, he⟩ := ih₂ σ j h; exact ⟨i, .inr (.inl hi), he⟩
    · obtain ⟨i, hi, he⟩ := ih₃ σ j h; exact ⟨i, .inr (.inr (.inl hi)), he⟩
    · obtain ⟨i, hi, he⟩ := ih₄ σ j h; exact ⟨i, .inr (.inr (.inr hi)), he⟩
  | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih => intro σ j h; exact ih σ j h
  | _ => intro σ j h; exact h.elim

theorem Tm.has_subst :
    ∀ (e : Tm) (σ : Nat → Tm) (s : Site), (e.subst σ).Has s →
      e.Has s ∨ ∃ i, e.Free i ∧ (σ i).Has s := by
  have bind : ∀ {n : Nat} {b : Tm} {σ : Nat → Tm} {s : Site},
      (∀ σ', (b.subst σ').Has s → b.Has s ∨ ∃ i, b.Free i ∧ (σ' i).Has s) →
      (b.subst (liftS n σ)).Has s → b.Has s ∨ ∃ i, b.Free (i + n) ∧ (σ i).Has s := by
    intro n b σ s ih h
    rcases ih _ h with h | ⟨i, hi, he⟩
    · exact .inl h
    · obtain ⟨hn, he'⟩ := liftS_has he
      exact .inr ⟨i - n, by rwa [Nat.sub_add_cancel hn], he'⟩
  intro e
  induction e with
  | var i => intro σ s h; exact .inr ⟨i, rfl, h⟩
  | lam b ih | fix b ih | scope b ih => intro σ s h; exact bind (ih · s) h
  | let_ e b ih₁ ih₂ =>
    intro σ s h
    rcases h with h | h
    · exact (ih₁ σ s h).imp .inl fun ⟨i, hi, he⟩ => ⟨i, .inl hi, he⟩
    · exact (bind (ih₂ · s) h).imp .inr fun ⟨i, hi, he⟩ => ⟨i, .inr hi, he⟩
  | letrec f b ih₁ ih₂ =>
    intro σ s h
    rcases h with h | h
    · exact (bind (ih₁ · s) h).imp .inl fun ⟨i, hi, he⟩ => ⟨i, .inl hi, he⟩
    · exact (bind (ih₂ · s) h).imp .inr fun ⟨i, hi, he⟩ => ⟨i, .inr hi, he⟩
  | acons p b r ih₁ ih₂ =>
    intro σ s h
    rcases h with h | h
    · exact (bind (ih₁ · s) h).imp .inl fun ⟨i, hi, he⟩ => ⟨i, .inl hi, he⟩
    · exact (ih₂ σ s h).imp .inr fun ⟨i, hi, he⟩ => ⟨i, .inr hi, he⟩
  | aguard p g b r ih₁ ih₂ ih₃ =>
    intro σ s h
    rcases h with h | h | h
    · exact (bind (ih₁ · s) h).imp .inl fun ⟨i, hi, he⟩ => ⟨i, .inl hi, he⟩
    · exact (bind (ih₂ · s) h).imp (.inr ∘ .inl) fun ⟨i, hi, he⟩ => ⟨i, .inr (.inl hi), he⟩
    · exact (ih₃ σ s h).imp (.inr ∘ .inr) fun ⟨i, hi, he⟩ => ⟨i, .inr (.inr hi), he⟩
  | app _ _ ih₁ ih₂ | rcons _ _ _ ih₁ ih₂ | update _ _ _ ih₁ ih₂ | match_ _ _ ih₁ ih₂
  | try_ _ _ ih₁ ih₂ | handle _ _ ih₁ ih₂ =>
    intro σ s h
    rcases h with h | h
    · exact (ih₁ σ s h).imp .inl fun ⟨i, hi, he⟩ => ⟨i, .inl hi, he⟩
    · exact (ih₂ σ s h).imp .inr fun ⟨i, hi, he⟩ => ⟨i, .inr hi, he⟩
  | proj _ _ ih | task _ ih | await _ ih | lazy _ ih | force _ ih | raise _ ih | drec _ _ ih =>
    intro σ s h; exact ih σ s h
  | inside p e ih =>
    intro σ s h
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact (ih σ s h).imp (.inr ∘ .inr ∘ .inr) id
  | hdl _ _ _ _ ih₁ ih₂ ih₃ | hwith _ _ _ _ _ _ ih₁ ih₂ ih₃ | hkarm _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro σ s h
    have := ih₁ σ s; have := ih₂ σ s; have := ih₃ σ s
    simp only [Tm.subst, Tm.Has, Tm.Free] at h ⊢
    grind
  | hctl _ _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro σ s h
    have := ih₁ σ s; have := ih₂ σ s; have := ih₃ σ s; have := ih₄ σ s
    simp only [Tm.subst, Tm.Has, Tm.Free] at h ⊢
    grind
  | hres _ _ _ _ ih₁ ih₂ | hkeep _ _ _ _ _ ih₁ ih₂ =>
    intro σ s h
    have := ih₁ σ s; have := ih₂ σ s
    simp only [Tm.subst, Tm.Has, Tm.Free] at h ⊢
    grind
  | hdone _ _ ih | unw _ _ _ ih | settle _ _ ih =>
    intro σ s h
    have := ih σ s
    simp only [Tm.subst, Tm.Has, Tm.Free] at h ⊢
    grind
  | _ => intro σ s h; exact .inl h

/-- An atom of a scheme's type, outside its own binders, in the context's terms. -/
def Atom.down (k : Nat) : Atom → Option Atom
  | .v i => if i < k then none else some (.v (i - k))
  | .r p => some (.r p)
  | .o => some .o

@[simp] theorem Atom.down_up (k : Nat) (a : Atom) : Atom.down k (a.up k) = some a := by
  cases a <;> simp [Atom.down, Atom.up]

theorem Ty.reach_up (t : Ty) (k : Nat) (b : Atom) :
    (t.up k).reach b ↔ ∃ a, t.reach a ∧ b = a.up k := by
  rw [Ty.up_def, Ty.reach_substT]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> simp [Atom.substTy, shiftV] at h <;> subst h <;> exact ⟨_, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by cases a <;> simp [Atom.substTy, shiftV, Atom.up]⟩

/-- `⌈σ⌉` of a scheme: the atoms of its type other than its own variables. -/
def Scheme.reach (s : Scheme) : Caps := fun a => ∃ b, s.t.reach b ∧ Atom.down s.k b = some a

@[simp] theorem Scheme.reach_mono (t : Ty) (a : Atom) : (Scheme.mono t).reach a ↔ t.reach a := by
  simp only [Scheme.reach, Scheme.mono]
  constructor
  · rintro ⟨b, hb, h⟩; cases b <;> simp_all [Atom.down]
  · intro h; exact ⟨a, h, by cases a <;> simp [Atom.down]⟩

/-- `⌈·⌉` of a scheme commutes with substitution. -/
theorem Scheme.reach_substT (s : Scheme) (σ : Atom → Ty) (a : Atom) :
    (s.substT σ).reach a ↔ ∃ b, s.reach b ∧ (b.substTy σ).reach a := by
  simp only [Scheme.reach, Scheme.substT, Ty.reach_substT]
  constructor
  · rintro ⟨b, ⟨c, hc, hb⟩, hd⟩
    cases c with
    | v i =>
      by_cases hi : i < s.k
      · simp [Atom.substTy, liftT, hi] at hb; subst hb; simp [Atom.down, hi] at hd
      · simp only [Atom.substTy, liftT, hi, ite_false, Ty.reach_up] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        rw [Atom.down_up] at hd; cases hd
        exact ⟨.v (i - s.k), ⟨.v i, hc, by simp [Atom.down, hi]⟩, hx⟩
    | r p =>
      simp only [Atom.substTy, liftT, Ty.reach_up] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      rw [Atom.down_up] at hd; cases hd
      exact ⟨.r p, ⟨.r p, hc, rfl⟩, hx⟩
    | o =>
      simp only [Atom.substTy, Ty.reach_oty] at hb; subst hb
      simp [Atom.down] at hd; subst hd
      exact ⟨.o, ⟨.o, hc, rfl⟩, by simp [Atom.substTy]⟩
  · rintro ⟨b, ⟨c, hc, hd⟩, hb⟩
    refine ⟨a.up s.k, ⟨c, hc, ?_⟩, Atom.down_up _ _⟩
    cases c with
    | v i =>
      by_cases hi : i < s.k
      · simp [Atom.down, hi] at hd
      · simp [Atom.down, hi] at hd; subst hd
        simp [Atom.substTy, liftT, hi, Ty.reach_up]; exact ⟨a, hb, rfl⟩
    | r p =>
      simp [Atom.down] at hd; subst hd
      simp [Atom.substTy, liftT, Ty.reach_up]; exact ⟨a, hb, rfl⟩
    | o =>
      simp [Atom.down] at hd; subst hd
      simp [Atom.substTy, Ty.reach_oty] at hb ⊢; subst hb; rfl

theorem Scheme.reach_up (s : Scheme) (k : Nat) (a : Atom) :
    (s.up k).reach (a.up k) ↔ s.reach a := by
  rw [Scheme.up, Scheme.reach_substT]
  constructor
  · rintro ⟨b, hb, h⟩
    cases b <;> simp [Atom.substTy, shiftV, Atom.up] at h <;> cases a <;> simp_all
  · intro h; exact ⟨a, h, by cases a <;> simp [Atom.substTy, shiftV, Atom.up]⟩

/-- Run-time regions and cell types of locations written in a term. -/
def Tm.Atoms (Ψ : List Ty) (e : Tm) : Caps := fun a =>
  (∃ p, e.Has (.rgn p) ∧ a = .r p) ∨ ∃ l t, e.Has (.loc l) ∧ Ψ[l]? = some t ∧ t.reach a

/-- What a term holds in a context. -/
def held (Ψ : List Ty) (Γ : List Scheme) (e : Tm) : Caps := fun a =>
  (∃ i s, e.Free i ∧ Γ[i]? = some s ∧ s.reach a) ∨ e.Atoms Ψ a

def Caps.Sub (C C' : Caps) : Prop := ∀ a, C a → C' a

theorem Caps.Sub.refl (C : Caps) : Caps.Sub C C := fun _ h => h

theorem Caps.Sub.trans {a b c : Caps} (h₁ : Caps.Sub a b) (h₂ : Caps.Sub b c) : Caps.Sub a c :=
  fun n h => h₂ n (h₁ n h)

end Flick
