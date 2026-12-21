import Formal.Equiv.SimHead

/-!
# Contextual equivalence: eta expansions

`Tm.eta f` is `λx. f x`, `etaN k f` the expansion `k` times. A pair of eta (`Sim.etaA`,
`Sim.etaC`) relates a head to its expansion; applied, an expansion takes one step to the head
applied (`eta_beta`). The right side reduces the expansions it applies (`RJ.unEta`), as the pairs
of eta put them there: a value with a constructor or a constant at its head is related only to
the expansion, some times, of a value with that head (`Sim.ctor_head_eta`, `Sim.const_eta`).
-/

namespace Flick.Equiv

theorem vov_false' {t : Tm} (h : (∃ j, t = .var j) ∨ Value t) (hv : ¬ Value t)
    (hvar : ∀ j, t ≠ .var j) : False :=
  vov_false hv hvar h

theorem vov_value {t : Tm} (h : (∃ j, t = .var j) ∨ Value t) (hvar : ∀ j, t ≠ .var j) : Value t :=
  h.elim (fun ⟨j, hj⟩ => (hvar j hj).elim) id

theorem app_value_parts {f a : Tm} (h : Value (.app f a)) : Value f ∧ Value a := by
  cases h with
  | ctorApp hf _ he => exact ⟨hf, he⟩
  | constApp _ he => exact ⟨.const, he⟩

/-- A hypothesis that a term which is no variable and no value is one: absurd. -/
macro "vov_absurd" : tactic =>
  `(tactic| (exfalso; exact vov_false' ‹_› (fun h => by first | (cases h; done) | exact not_value_beta h) (fun _ h => by cases h)))

/-- `λx. f x`. -/
abbrev _root_.Flick.Tm.eta (f : Tm) : Tm := .lam (.app (f.rename (· + 1)) (.var 0))

/-- `f` expanded `k` times. -/
def etaN : Nat → Tm → Tm
  | 0, g => g
  | k + 1, g => (etaN k g).eta

theorem eta_beta (f v : Tm) : (Tm.app (f.rename (· + 1)) (.var 0)).subst (inst [v]) = .app f v := by
  simp only [Tm.subst]
  rw [subst_shift]
  rfl

theorem eta_closed {f : Tm} (h : f.eta.Closed) : f.Closed :=
  fun i hi => h i (Or.inl (free_rename_fwd f (· + 1) i hi))

variable {W : World}

/-- A pure step of the right side that reduces an expansion the pairs of eta put there. -/
theorem RJ.pureE {μ : List Tm} {b b' : Tm} (h : PHead b b') (hB : W.B) (hE : W.E)
    (hcl : b.Closed → b'.Closed) : RJ W μ b W μ b' :=
  ⟨.step ⟨[], b, b', OkE.nil, rfl, rfl, .inl ⟨h, rfl⟩⟩ .refl, World.le.refl _,
    fun _ h => h, fun _ h => h, fun _ _ h => h, .inr (.inr ⟨hB, hE⟩), hcl⟩

/-- The right side unfolds a global the pairs of globals put there. -/
theorem RJ.glob {μ : List Tm} {g : Nat} {v : Tm} (hg : W.R.glob g = some v) (hB : W.B) (hE : W.E)
    (hcl : v.Closed) : RJ W μ (.glob g) W μ v :=
  ⟨.glob (E := []) OkE.nil hg .refl, World.le.refl _, fun _ h => h, fun _ h => h, fun _ _ h => h,
    .inr (.inr ⟨hB, hE⟩), fun _ => hcl⟩

/-- **The right side reduces the expansions it applies.** -/
theorem RJ.unEta {μ : List Tm} {v : Tm} (hv : Value v) :
    ∀ {k : Nat} {g : Tm}, (0 < k → W.B ∧ W.E) → RJ W μ (.app (etaN k g) v) W μ (.app g v)
  | 0, _, _ => RJ.refl _ _
  | k + 1, g, hk => by
    obtain ⟨hB, hE⟩ := hk (Nat.succ_pos _)
    have hp : PHead (.app (etaN (k + 1) g) v) (.app (etaN k g) v) := by
      have := PHead.beta (b := .app ((etaN k g).rename (· + 1)) (.var 0)) hv
      rwa [eta_beta] at this
    have h₁ : RJ W μ (.app (etaN (k + 1) g) v) W μ (.app (etaN k g) v) :=
      RJ.pureE hp hB hE fun hc i hi =>
        hi.elim (fun h => eta_closed (f := etaN k g) (fun j hj => hc j (.inl hj)) i h)
          (fun h => hc i (.inr h))
    exact h₁.trans (RJ.unEta hv (fun _ => ⟨hB, hE⟩))

/-- **A constant** related to a variable or a value is related to its expansion, some times. -/
theorem Sim.const_eta {x : Pos} {a b : Tm} (h : Sim W x a b) {c : Const} (ha : a = .const c)
    (hb : (∃ j, b = .var j) ∨ Value b) : ∃ k, b = etaN k (.const c) ∧ (0 < k → W.B ∧ W.E) := by
  induction h with
  | const => cases ha; exact ⟨0, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | etaC hB hE hbe _ hf' _ _ ih =>
    subst hbe
    obtain ⟨k, rfl, -⟩ := ih ha hf'
    exact ⟨k + 1, rfl, fun _ => ⟨hB, hE⟩⟩
  | bornS _ _ _ hs => subst ha; rcases hs with h | h | h | h | h <;> cases h
  | _ =>
    first
      | (cases ha; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) hb).elim

/-- **A constructor** related to a variable or a value is related to its expansion, some times. -/
theorem Sim.ctor_eta {x : Pos} {a b : Tm} (h : Sim W x a b) {K : Name} (ha : a = .ctor K)
    (hb : (∃ j, b = .var j) ∨ Value b) : ∃ k, b = etaN k (.ctor K) ∧ (0 < k → W.B ∧ W.E) := by
  induction h with
  | ctor => cases ha; exact ⟨0, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | etaC hB hE hbe _ hf' _ _ ih =>
    subst hbe
    obtain ⟨k, rfl, -⟩ := ih ha hf'
    exact ⟨k + 1, rfl, fun _ => ⟨hB, hE⟩⟩
  | bornS _ _ _ hs => subst ha; rcases hs with h | h | h | h | h <;> cases h
  | _ =>
    first
      | (cases ha; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) hb).elim

/-- **A value with a constructor at its head** related to a variable or a value is related to an
expansion, some times, of a value with that head. -/
theorem Sim.ctor_head_eta {x : Pos} {a b : Tm} (h : Sim W x a b) (ha : Value a) {K : Name}
    (hK : a.head = .ctor K) (hb : (∃ j, b = .var j) ∨ Value b) :
    ∃ k g, b = etaN k g ∧ (0 < k → W.B ∧ W.E) ∧ Value g ∧ g.head = .ctor K ∧ Sim W .any a g := by
  induction h with
  | ctor => exact ⟨0, _, rfl, fun h => absurd h (Nat.lt_irrefl 0), .ctor, hK, .ctor⟩
  | @app _ f f' e e' _ h₁ h₂ ih₁ _ | @appV f f' e e' _ _ h₁ h₂ ih₁ _ =>
    have hb' : Value (Tm.app f' e') := hb.elim (fun ⟨_, h⟩ => by cases h) id
    cases ha with
    | constApp => simp [Tm.head] at hK
    | ctorApp hf hfK _ =>
      simp only [Tm.head] at hK
      have hf' : Value f' := by cases hb' with
        | ctorApp h _ _ => exact h
        | constApp => exact .const
      obtain ⟨k, g, rfl, -, -, hgK, -⟩ := ih₁ hf hK (.inr hf')
      cases k with
      | zero =>
        exact ⟨0, _, rfl, fun h => absurd h (Nat.lt_irrefl 0), hb', by simpa [Tm.head, etaN] using hgK,
          .app (by decide) h₁.lower h₂.lower⟩
      | succ k => cases hb' with
        | ctorApp _ h _ => simp [etaN, Tm.head] at h
  | etaC hB hE hbe _ hf' hs _ ih =>
    subst hbe
    obtain ⟨k, g, rfl, -, hg, hgK, hag⟩ := ih ha hK hf'
    exact ⟨k + 1, g, rfl, fun _ => ⟨hB, hE⟩, hg, hgK, hag⟩
  | bornS _ _ _ hs => rcases hs with rfl | rfl | rfl | rfl | rfl <;> cases ha
  | appK hs =>
    cases ha with
    | ctorApp hf => exact (hs.not_value hf).elim
    | constApp => simp [Tm.Spine] at hs
  | _ =>
    first
      | (cases ha; done)
      | (simp [Tm.head] at hK; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) hb).elim

/-! ## What typing gives about expansions -/

/-- A value of the form of a function: what a typed program applies. A lease, `leaseOf` applied
once, is none: it is a value of a nominal type. -/
def _root_.Flick.Tm.FnShape : Tm → Prop
  | .lam _ | .fix _ | .const _ | .ctor _ | .kont _ _ => True
  | .app f _ => f ≠ .const .leaseOf
  | _ => False

/-- Every expansion `λx. g x` of a value, outside the bodies of arms, expands a function: what
typing gives, as `g` is applied. The record of a dictionary is a spine of fields. -/
def _root_.Flick.Tm.EtaOk : Tm → Prop
  | .lam b => (∀ g, b = .app g (.var 0) → Value g → g.FnShape) ∧ b.EtaOk
  | .app f a | .let_ f a | .letrec f a | .rcons _ f a | .update f _ a | .match_ f a
  | .try_ f a | .handle f a | .hres _ _ f a => f.EtaOk ∧ a.EtaOk
  | .acons _ _ r | .aguard _ _ _ r => r.EtaOk
  | .fix b | .task b | .await b | .lazy b | .force b | .raise b | .scope b | .proj b _
  | .inside _ b | .hdone _ b | .unw _ _ b | .settle _ b => b.EtaOk
  | .drec _ r => r.EtaOk ∧ r.DSpine
  | .hdl _ al r e | .hwith _ _ _ al r e => al.EtaOk ∧ r.EtaOk ∧ e.EtaOk
  | .hkeep _ _ _ al e => al.EtaOk ∧ e.EtaOk
  | .hkarm _ _ _ al a k => al.EtaOk ∧ a.EtaOk ∧ k.EtaOk
  | .hctl _ _ _ _ _ al r a k => al.EtaOk ∧ r.EtaOk ∧ a.EtaOk ∧ k.EtaOk
  | _ => True

/-- `p` reads a λ with no constructor and no application pattern, and reads values as fields: what
typing gives, as those patterns read data. The arguments of an application pattern are read once
its head matched. -/
def PatLam : Pat → Tm → Prop
  | .ctor _, .lam _ => False
  | .app _ _, .lam _ => False
  | .app p q, .app f e => PatLam p f ∧ ∀ δ, matchP p f = some δ → PatLam q e
  | .rfield l p r, v => (∀ x, v.field l = some x → Value x ∧ PatLam p x) ∧ PatLam r v
  | .or p q, v => PatLam p v ∧ PatLam q v
  | _, _ => True

theorem liftR_id (n : Nat) : liftR n (fun i => i) = fun i => i := by
  funext i; simp only [liftR]; split <;> omega

theorem head_of_rename {ξ : Nat → Nat} {K : Name} : ∀ {g : Tm}, (g.rename ξ).head = .ctor K →
    g.head = .ctor K := by
  intro g
  induction g <;> simp_all [Tm.head, Tm.rename]

theorem _root_.Flick.Tm.rename_id' (t : Tm) : t.rename (fun i => i) = t := by
  induction t <;> simp_all [Tm.rename, liftR_id]

theorem _root_.Flick.Value.of_rename {ξ : Nat → Nat} : ∀ {f : Tm}, Value (f.rename ξ) → Value f := by
  intro f
  induction f with
  | app g e ihg ihe =>
    intro h
    simp only [Tm.rename] at h
    generalize hg' : g.rename ξ = g' at h
    cases h with
    | ctorApp hg hK he => subst hg'; exact .ctorApp (ihg hg) (head_of_rename hK) (ihe he)
    | constApp hc he =>
      cases g <;> simp [Tm.rename] at hg'
      subst hg'
      exact .constApp hc (ihe he)
  | rcons l e r ihe ihr =>
    intro h; simp only [Tm.rename] at h
    cases h with | rcons h₁ h₂ => exact .rcons (ihe h₁) (ihr h₂)
  | _ => intro h; simp only [Tm.rename] at h; cases h <;> constructor

theorem _root_.Flick.Tm.FnShape.of_rename {ξ : Nat → Nat} {f : Tm} (h : (f.rename ξ).FnShape) :
    f.FnShape := by
  cases f <;> simp_all [Tm.rename, Tm.FnShape]
  rintro rfl; simp [Tm.rename] at h

/-- The head of an expansion that typing keeps: function-shaped, with its own expansions kept. -/
theorem eta_head_ok {ξ : Nat → Nat} {b f : Tm} (h : ((Tm.lam b).rename ξ).EtaOk)
    (hb : b = .app (f.rename (· + 1)) (.var 0)) :
    (Value f → f.FnShape) ∧ ∃ ξ', (f.rename ξ').EtaOk := by
  subst hb
  simp only [Tm.rename, Tm.EtaOk, Tm.rename_rename] at h
  obtain ⟨h₁, h₂, -⟩ := h
  refine ⟨fun hv => ?_, ⟨_, h₂⟩⟩
  have := h₁ (f.rename (liftR 1 ξ ∘ fun x => x + 1)) (by simp [liftR]) hv.rename
  exact this.of_rename

/-- A variable related to a variable or a value: a variable, or an expansion. -/
theorem Sim.var_l {x : Pos} {a b : Tm} (h : Sim W x a b) {j : Nat} (ha : a = .var j)
    (hb : (∃ j, b = .var j) ∨ Value b) : b.FnShape ∨ ∃ j, b = .var j := by
  cases h with
  | var => exact .inr ⟨_, rfl⟩
  | etaC => exact .inl trivial
  | bornS _ _ _ hs => subst ha; rcases hs with h | h | h | h | h <;> cases h
  | _ =>
    first
      | (cases ha; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) hb).elim

/-- A variable or a value related to a variable: a variable, or an expansion. -/
theorem Sim.var_r {x : Pos} {a b : Tm} (h : Sim W x a b) {j : Nat} (hb : b = .var j)
    (ha : (∃ j, a = .var j) ∨ Value a) : a.FnShape ∨ ∃ j, a = .var j := by
  cases h with
  | var => exact .inr ⟨_, rfl⟩
  | etaA => exact .inl trivial
  | _ =>
    first
      | (cases hb; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) ha).elim
      | (subst hb; rename_i h; exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) h).elim)

/-- **A function-shaped value** whose expansions typing keeps is related only to a function-shaped
value or a variable. -/
theorem Sim.fn_r {x : Pos} {a b : Tm} (h : Sim W x a b) (ha : Value a) (hfa : a.FnShape)
    (hea : ∃ ξ, (a.rename ξ).EtaOk) (hb : (∃ j, b = .var j) ∨ Value b) :
    b.FnShape ∨ ∃ j, b = .var j := by
  induction h with
  | etaA _ _ hbe hf _ hs _ ih =>
    obtain ⟨ξ, hξ⟩ := hea
    obtain ⟨hff, ξ', hξ'⟩ := eta_head_ok hξ hbe
    rcases hf with ⟨j, rfl⟩ | hvf
    · exact hs.var_l rfl hb
    · exact ih hvf (hff hvf) ⟨ξ', hξ'⟩ hb
  | etaC => exact .inl trivial
  | betaA => exact absurd ha not_value_beta
  | bornS _ _ _ hs => rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [Tm.FnShape] at hfa
  | app _ hs _ | appK _ hs _ | appV _ _ hs _ =>
    rcases hb with ⟨j, hj⟩ | hb
    · cases hj
    · refine .inl ?_
      simp only [Tm.FnShape] at hfa ⊢
      rintro rfl; exact hfa (hs.head_const_r ha)
  | _ =>
    first
      | (exact .inl trivial)
      | (cases ha; done)
      | (simp [Tm.FnShape] at hfa; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) hb).elim

/-- **A function-shaped value** whose expansions typing keeps is related only to a function-shaped
value or a variable, the other way round. -/
theorem Sim.fn_l {x : Pos} {a b : Tm} (h : Sim W x a b) (hb : Value b) (hfb : b.FnShape)
    (heb : ∃ ξ, (b.rename ξ).EtaOk) (ha : (∃ j, a = .var j) ∨ Value a) :
    a.FnShape ∨ ∃ j, a = .var j := by
  induction h with
  | etaC _ _ hbe _ hf' hs _ ih =>
    obtain ⟨ξ, hξ⟩ := heb
    obtain ⟨hff, ξ', hξ'⟩ := eta_head_ok hξ hbe
    rcases hf' with ⟨j, rfl⟩ | hvf
    · exact hs.var_r rfl ha
    · exact ih hvf (hff hvf) ⟨ξ', hξ'⟩ ha
  | etaA => exact .inl trivial
  | betaC => exact absurd hb not_value_beta
  | app _ hs _ | appK _ hs _ | appV _ _ hs _ =>
    rcases ha with ⟨j, hj⟩ | ha
    · cases hj
    · refine .inl ?_
      simp only [Tm.FnShape] at hfb ⊢
      rintro rfl; exact hfb (hs.head_const_l hb)
  | _ =>
    first
      | (exact .inl trivial)
      | (cases hb; done)
      | (simp [Tm.FnShape] at hfb; done)
      | exact (vov_false (by intro h; first | (cases h; done) | exact not_value_beta h) (by intro _ h; cases h) ha).elim

/-- A function-shaped value or a variable has no field, and only a binding pattern or an
application or constructor pattern can match it. -/
theorem inert_field {t : Tm} (h : t.FnShape ∨ ∃ j, t = .var j) (l : Label) : t.field l = none := by
  rcases h with h | ⟨j, rfl⟩
  · cases t <;> simp_all [Tm.FnShape, Tm.field]
  · rfl

theorem inert_setField {t : Tm} (h : t.FnShape ∨ ∃ j, t = .var j) (l : Label) (w : Tm) :
    t.setField l w = none := by
  rcases h with h | ⟨j, rfl⟩
  · cases t <;> simp_all [Tm.FnShape, Tm.setField]
  · rfl

/-- A pattern that is neither a binding, nor an application, nor a constructor pattern does not
match a function-shaped value or a variable: it reads literals and records. -/
theorem inert_matchP {t : Tm} (h : t.FnShape ∨ ∃ j, t = .var j) :
    ∀ {p : Pat}, (∀ q r, p ≠ .app q r) → (∀ K, p ≠ .ctor K) → p ≠ .wild → p ≠ .var →
      (∀ q r, p ≠ .or q r) → matchP p t = none := by
  intro p h₁ h₂ h₃ h₄ h₅
  cases p with
  | lit l =>
    rcases h with h | ⟨j, rfl⟩
    · cases t <;> simp_all [Tm.FnShape, matchP]
    · simp [matchP]
  | rany =>
    rcases h with h | ⟨j, rfl⟩
    · cases t <;> simp_all [Tm.FnShape, matchP]
    · simp [matchP]
  | rfield l q r => simp [matchP, inert_field h]
  | app => exact (h₁ _ _ rfl).elim
  | ctor => exact (h₂ _ rfl).elim
  | wild => exact (h₃ rfl).elim
  | var => exact (h₄ rfl).elim
  | or => exact (h₅ _ _ rfl).elim

/-- The right side of a pair of eta whose left side typing keeps. -/
theorem etaA_inert {b f f' : Tm} (hl : (Tm.lam b).EtaOk)
    (hbe : b = .app (f.rename (· + 1)) (.var 0)) (hf : (∃ j, f = .var j) ∨ Value f)
    (hf' : (∃ j, f' = .var j) ∨ Value f') (hs : Sim W .any f f') :
    f'.FnShape ∨ ∃ j, f' = .var j := by
  obtain ⟨hff, ξ', hξ'⟩ := eta_head_ok (ξ := fun i => i) (by rw [Tm.rename_id']; exact hl) hbe
  rcases hf with ⟨j, rfl⟩ | hvf
  · exact hs.var_l rfl hf'
  · exact hs.fn_r hvf (hff hvf) ⟨ξ', hξ'⟩ hf'

/-- The left side of a pair of eta the other way round whose right side typing keeps. -/
theorem etaC_inert {b' f f' : Tm} (hr : (Tm.lam b').EtaOk)
    (hbe : b' = .app (f'.rename (· + 1)) (.var 0)) (hf : (∃ j, f = .var j) ∨ Value f)
    (hf' : (∃ j, f' = .var j) ∨ Value f') (hs : Sim W .any f f') :
    f.FnShape ∨ ∃ j, f = .var j := by
  obtain ⟨hff, ξ', hξ'⟩ := eta_head_ok (ξ := fun i => i) (by rw [Tm.rename_id']; exact hr) hbe
  rcases hf' with ⟨j, rfl⟩ | hvf
  · exact hs.var_r rfl hf
  · exact hs.fn_l hvf (hff hvf) ⟨ξ', hξ'⟩ hf

theorem _root_.Flick.Tm.EtaOk.field {l : Label} : ∀ {v x : Tm}, v.EtaOk → v.field l = some x →
    x.EtaOk := by
  intro v
  induction v with
  | rcons l' e r _ ihr =>
    intro x hv hx
    simp only [Tm.field] at hx
    split at hx
    · cases hx; exact hv.1
    · exact ihr hv.2 hx
  | drec c r ih => intro x hv hx; exact ih hv.1 hx
  | _ => intro x _ hx; simp [Tm.field] at hx

/-- What typing gives a thread about eta: its expansions expand functions (`Tm.EtaOk`), the
pattern a match or a handler it runs next reads no λ as data (`PatLam`), and a handler it runs
next matches a value. -/
def _root_.Flick.Tm.EtaInv (t : Tm) : Prop :=
  t.EtaOk ∧
  (∀ E v p b rest, OkE E → Value v →
    (t = plug E (.match_ v (.acons p b rest)) ∨ (∃ g, t = plug E (.match_ v (.aguard p g b rest))) ∨
     t = plug E (.handle v (.acons p b rest)) ∨ (∃ g, t = plug E (.handle v (.aguard p g b rest)))) →
    PatLam p v) ∧
  (∀ E v al, OkE E → t = plug E (.handle v al) → Value v)

theorem _root_.Flick.Tm.EtaOk.frame_inner {F : Frame} {a : Tm} (h : (F.plug a).EtaOk) : a.EtaOk := by
  cases F <;> simp only [Frame.plug, Tm.EtaOk] at h <;> simp_all

theorem _root_.Flick.Tm.EtaOk.plug_inner : ∀ {E : List Frame} {a : Tm}, (plug E a).EtaOk → a.EtaOk
  | [], _, h => h
  | F :: E, a, h => Tm.EtaOk.frame_inner (F := F) (Tm.EtaOk.plug_inner (E := E) (a := F.plug a) h)

theorem _root_.Flick.Tm.EtaInv.plug_inner {E : List Frame} {r : Tm} (h : (plug E r).EtaInv)
    (hE : OkE E) : r.EtaInv := by
  refine ⟨h.1.plug_inner, fun E₀ v p b rest hE₀ hv hr => ?_, fun E₀ v al hE₀ hr => ?_⟩
  · refine h.2.1 (E₀ ++ E) v p b rest (hE₀.append' hE) hv ?_
    rcases hr with rfl | ⟨g, rfl⟩ | rfl | ⟨g, rfl⟩
    · exact .inl (plug_append E₀ E _).symm
    · exact .inr (.inl ⟨g, (plug_append E₀ E _).symm⟩)
    · exact .inr (.inr (.inl (plug_append E₀ E _).symm))
    · exact .inr (.inr (.inr ⟨g, (plug_append E₀ E _).symm⟩))
  · subst hr
    exact h.2.2 (E₀ ++ E) v al (hE₀.append' hE) (plug_append E₀ E _).symm

/-- The pattern a match at the top reads. -/
theorem _root_.Flick.Tm.EtaInv.match_ {v b rest : Tm} {q : Pat} (h : (Tm.match_ v (.acons q b rest)).EtaInv)
    (hv : Value v) : PatLam q v :=
  h.2.1 [] v q b rest OkE.nil hv (.inl rfl)

theorem _root_.Flick.Tm.EtaInv.guard {v g b rest : Tm} {q : Pat}
    (h : (Tm.match_ v (.aguard q g b rest)).EtaInv) (hv : Value v) : PatLam q v :=
  h.2.1 [] v q b rest OkE.nil hv (.inr (.inl ⟨g, rfl⟩))

theorem _root_.Flick.Tm.EtaInv.handle {v b rest : Tm} {q : Pat}
    (h : (Tm.handle v (.acons q b rest)).EtaInv) (hv : Value v) : PatLam q v :=
  h.2.1 [] v q b rest OkE.nil hv (.inr (.inr (.inl rfl)))

theorem _root_.Flick.Tm.EtaInv.hguard {v g b rest : Tm} {q : Pat}
    (h : (Tm.handle v (.aguard q g b rest)).EtaInv) (hv : Value v) : PatLam q v :=
  h.2.1 [] v q b rest OkE.nil hv (.inr (.inr (.inr ⟨g, rfl⟩)))

theorem _root_.Flick.Tm.EtaInv.handle_value {v al : Tm} (h : (Tm.handle v al).EtaInv) : Value v :=
  h.2.2 [] v al OkE.nil rfl

end Flick.Equiv
