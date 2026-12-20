/-!
# Unified effect stages and the `Alloc ⊆ State ⊆ IO` hierarchy (`#2275` / ERGO-05)

In the unified effect model, a stage is simply a pair of a service row and an
error row: `Stage.pure = ⟨Row.none, Row.none⟩ = Stage.rt Row.none Row.none`.
There is no hidden impurity bit distinguishing `a ->{} b` from `a -> b`.

Capabilities that previously relied on `->{}` being non-pure move into a
three-level sealed hierarchy inside `ServiceRow`:

  `Alloc ⊆ State ⊆ IO`

- `Alloc`: allocating cells with identity (`Ref.make`, `lazy { … }`, concurrent
  cells, arenas, memo maps).
- `State`: reading or mutating shared mutable state (`Ref.get`, `Ref.set`,
  forcing a `Lazy`, concurrent cell operations, `Owned`/`Confined` storage).
- `IO`: external/host/ambient effects (unannotated `foreign` bindings,
  `Host.raw_*`, `Stdio`, `Crypto`, `DateTime`, `Observe`, `Cli`, `Vm.Sqlite`).

All three built-in effects are sealed (`Detached` and `NoControl`): user
`provide` cannot discharge them; root runners provide `IO` (which implies
`State` and `Alloc`).
-/

namespace Flick.UnifiedEffects

abbrev Name := String

/-- Service-row tags: the sealed three-level impurity hierarchy, user services,
and local-state regions `mut s`. -/
inductive EffTag where
  | alloc
  | state
  | io
  | svc (name : Name)
  | mutS (region : Nat)
  deriving DecidableEq, Repr

/-- Whether a tag belongs to the sealed built-in impurity hierarchy (`Alloc`,
`State`, `IO`), which user `provide` cannot intercept or discharge. -/
def EffTag.sealed : EffTag → Bool
  | .alloc | .state | .io => true
  | .svc _ | .mutS _ => false

/-- All sealed impurity tags are `Detached` and `NoControl`. -/
def EffTag.detached (t : EffTag) : Prop := t.sealed = true
def EffTag.noControl (t : EffTag) : Prop := t.sealed = true

/-- Elements of a service or error row: a tag or a row variable. -/
inductive Elem where
  | tag (t : EffTag)
  | rv (v : Nat)
  deriving DecidableEq, Repr

/-- A row as an extensional predicate over elements. -/
abbrev Row := Elem → Prop

def Row.none : Row := fun _ => False

def Row.union (r₁ r₂ : Row) : Row := fun x => r₁ x ∨ r₂ x

def Row.Sub (r₁ r₂ : Row) : Prop := ∀ x, r₁ x → r₂ x

/-- Upward-closed meaning of a single tag under `Alloc ⊆ State ⊆ IO`:
- `Alloc` stands for `{Alloc}`
- `State` stands for `{Alloc, State}`
- `IO` stands for `{Alloc, State, IO}`
- any user service or `mut s` stands for itself. -/
def Row.ofTag : EffTag → Row
  | .alloc => fun x => x = .tag .alloc
  | .state => fun x => x = .tag .alloc ∨ x = .tag .state
  | .io => fun x => x = .tag .alloc ∨ x = .tag .state ∨ x = .tag .io
  | .svc n => fun x => x = .tag (.svc n)
  | .mutS s => fun x => x = .tag (.mutS s)

abbrev Row.alloc : Row := Row.ofTag .alloc
abbrev Row.state : Row := Row.ofTag .state
abbrev Row.io : Row := Row.ofTag .io
abbrev Row.svc (n : Name) : Row := Row.ofTag (.svc n)
abbrev Row.mutS (s : Nat) : Row := Row.ofTag (.mutS s)
def Row.var (v : Nat) : Row := fun x => x = .rv v

/-- Remove a single unsealed tag from a row (used by `try` and `provide`).
Sealed tags (`Alloc`, `State`, `IO`) are never removed by user handlers. -/
def Row.remove (t : EffTag) (r : Row) : Row :=
  fun x => r x ∧ (t.sealed = false → x ≠ .tag t)

/-- Row substitution replacing row variables by concrete rows. -/
def Row.subst (σ : Nat → Row) (r : Row) : Row :=
  fun x => (∃ t, x = .tag t ∧ r (.tag t)) ∨ ∃ v, r (.rv v) ∧ σ v x

/-- Row equivalence is extensional equality. -/
theorem Row.sub_refl (r : Row) : Row.Sub r r := fun _ h => h

theorem Row.sub_trans {r₁ r₂ r₃ : Row} (h₁ : Row.Sub r₁ r₂) (h₂ : Row.Sub r₂ r₃) :
    Row.Sub r₁ r₃ := fun x hx => h₂ x (h₁ x hx)

theorem Row.none_sub (r : Row) : Row.Sub Row.none r := fun _ h => h.elim

theorem Row.sub_union_left (r₁ r₂ : Row) : Row.Sub r₁ (Row.union r₁ r₂) :=
  fun _ h => .inl h

theorem Row.sub_union_right (r₁ r₂ : Row) : Row.Sub r₂ (Row.union r₁ r₂) :=
  fun _ h => .inr h

theorem Row.union_sub {r₁ r₂ r₃ : Row} (h₁ : Row.Sub r₁ r₃) (h₂ : Row.Sub r₂ r₃) :
    Row.Sub (Row.union r₁ r₂) r₃ :=
  fun x hx => hx.elim (h₁ x) (h₂ x)

theorem Row.union_mono {r₁ r₁' r₂ r₂' : Row} (h₁ : Row.Sub r₁ r₁') (h₂ : Row.Sub r₂ r₂') :
    Row.Sub (Row.union r₁ r₂) (Row.union r₁' r₂') :=
  Row.union_sub (Row.sub_trans h₁ (Row.sub_union_left _ _))
    (Row.sub_trans h₂ (Row.sub_union_right _ _))

@[simp] theorem Row.union_none_left (r : Row) : Row.union Row.none r = r := by
  funext x; exact propext ⟨fun h => h.elim False.elim id, .inr⟩

@[simp] theorem Row.union_none_right (r : Row) : Row.union r Row.none = r := by
  funext x; exact propext ⟨fun h => h.elim id False.elim, .inl⟩

theorem Row.union_comm (r₁ r₂ : Row) : Row.union r₁ r₂ = Row.union r₂ r₁ := by
  funext x; exact propext or_comm

theorem Row.union_assoc (r₁ r₂ r₃ : Row) :
    Row.union (Row.union r₁ r₂) r₃ = Row.union r₁ (Row.union r₂ r₃) := by
  funext x; exact propext or_assoc

/-- **Hierarchy law 1:** `Alloc ⊆ State`. -/
theorem alloc_sub_state : Row.Sub Row.alloc Row.state := by
  intro x hx; exact .inl hx

/-- **Hierarchy law 2:** `State ⊆ IO`. -/
theorem state_sub_io : Row.Sub Row.state Row.io := by
  intro x hx
  rcases hx with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **Hierarchy law 3:** `Alloc ⊆ IO`. -/
theorem alloc_sub_io : Row.Sub Row.alloc Row.io :=
  Row.sub_trans alloc_sub_state state_sub_io

/-- **Normalization law 1:** `{Alloc, State} = {State}`. -/
theorem norm_alloc_state : Row.union Row.alloc Row.state = Row.state := by
  funext x; apply propext
  constructor
  · rintro (h | h)
    · exact alloc_sub_state x h
    · exact h
  · exact .inr

/-- **Normalization law 2:** `{State, IO} = {IO}`. -/
theorem norm_state_io : Row.union Row.state Row.io = Row.io := by
  funext x; apply propext
  constructor
  · rintro (h | h)
    · exact state_sub_io x h
    · exact h
  · exact .inr

/-- **Normalization law 3:** `{Alloc, IO} = {IO}`. -/
theorem norm_alloc_io : Row.union Row.alloc Row.io = Row.io := by
  funext x; apply propext
  constructor
  · rintro (h | h)
    · exact alloc_sub_io x h
    · exact h
  · exact .inr

/-- User `remove` cannot eliminate any sealed tag (`Alloc`, `State`, `IO`). -/
theorem remove_sealed_eq {t : EffTag} (hs : t.sealed = true) (r : Row) :
    Row.remove t r = r := by
  funext x; apply propext
  simp [Row.remove, hs]

theorem Row.subst_none (σ : Nat → Row) : Row.subst σ Row.none = Row.none := by
  funext x; apply propext; simp [Row.subst, Row.none]

theorem Row.subst_ofTag (σ : Nat → Row) (t : EffTag) :
    Row.subst σ (Row.ofTag t) = Row.ofTag t := by
  funext x; apply propext
  cases t with
  | alloc =>
    simp only [Row.subst, Row.ofTag]
    constructor
    · rintro (⟨_, rfl, h⟩ | ⟨_, h, _⟩)
      · exact h
      · cases h
    · intro h; exact .inl ⟨.alloc, h, rfl⟩
  | state =>
    simp only [Row.subst, Row.ofTag]
    constructor
    · rintro (⟨_, rfl, h⟩ | ⟨_, h | h, _⟩)
      · exact h
      · cases h
      · cases h
    · rintro (rfl | rfl)
      · exact .inl ⟨.alloc, rfl, .inl rfl⟩
      · exact .inl ⟨.state, rfl, .inr rfl⟩
  | io =>
    simp only [Row.subst, Row.ofTag]
    constructor
    · rintro (⟨_, rfl, h⟩ | ⟨_, h | h | h, _⟩)
      · exact h
      · cases h
      · cases h
      · cases h
    · rintro (rfl | rfl | rfl)
      · exact .inl ⟨.alloc, rfl, .inl rfl⟩
      · exact .inl ⟨.state, rfl, .inr (.inl rfl)⟩
      · exact .inl ⟨.io, rfl, .inr (.inr rfl)⟩
  | svc n =>
    simp only [Row.subst, Row.ofTag]
    constructor
    · rintro (⟨_, rfl, h⟩ | ⟨_, h, _⟩)
      · exact h
      · cases h
    · intro h; exact .inl ⟨.svc n, h, rfl⟩
  | mutS s =>
    simp only [Row.subst, Row.ofTag]
    constructor
    · rintro (⟨_, rfl, h⟩ | ⟨_, h, _⟩)
      · exact h
      · cases h
    · intro h; exact .inl ⟨.mutS s, h, rfl⟩

theorem Row.subst_var (σ : Nat → Row) (v : Nat) : Row.subst σ (Row.var v) = σ v := by
  funext x; apply propext
  simp only [Row.subst, Row.var]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨w, hw, hx⟩)
    · cases h
    · cases hw; exact hx
  · intro hx; exact .inr ⟨v, rfl, hx⟩

theorem Row.subst_union (σ : Nat → Row) (r₁ r₂ : Row) :
    Row.subst σ (Row.union r₁ r₂) = Row.union (Row.subst σ r₁) (Row.subst σ r₂) := by
  funext x; apply propext
  simp only [Row.subst, Row.union]
  constructor
  · rintro (⟨t, rfl, h | h⟩ | ⟨v, h | h, hv⟩)
    · exact .inl (.inl ⟨t, rfl, h⟩)
    · exact .inr (.inl ⟨t, rfl, h⟩)
    · exact .inl (.inr ⟨v, h, hv⟩)
    · exact .inr (.inr ⟨v, h, hv⟩)
  · rintro ((⟨t, rfl, h⟩ | ⟨v, h, hv⟩) | (⟨t, rfl, h⟩ | ⟨v, h, hv⟩))
    · exact .inl ⟨t, rfl, .inl h⟩
    · exact .inr ⟨v, .inl h, hv⟩
    · exact .inl ⟨t, rfl, .inr h⟩
    · exact .inr ⟨v, .inr h, hv⟩

theorem Row.subst_mono {σ : Nat → Row} {r₁ r₂ : Row} (h : Row.Sub r₁ r₂) :
    Row.Sub (Row.subst σ r₁) (Row.subst σ r₂) := by
  intro x hx
  rcases hx with ⟨t, rfl, ht⟩ | ⟨v, hv, hσ⟩
  · exact .inl ⟨t, rfl, h _ ht⟩
  · exact .inr ⟨v, h _ hv, hσ⟩

/-- **Unified stage:** a pair of a service row and an error row.
There is no separate pure/runtime bit: `Stage.pure = ⟨Row.none, Row.none⟩`. -/
structure Stage where
  svc : Row
  err : Row

abbrev Stage.pure : Stage := ⟨Row.none, Row.none⟩
abbrev Stage.rt (r e : Row) : Stage := ⟨r, e⟩

/-- **Definitional unity:** `->{}` (`Stage.rt Row.none Row.none`) and `->`
(`Stage.pure`) are identical. -/
theorem Stage.rt_empty_eq_pure : Stage.rt Row.none Row.none = Stage.pure := rfl

def Stage.le (φ₁ φ₂ : Stage) : Prop :=
  Row.Sub φ₁.svc φ₂.svc ∧ Row.Sub φ₁.err φ₂.err

def Stage.join (φ₁ φ₂ : Stage) : Stage :=
  ⟨Row.union φ₁.svc φ₂.svc, Row.union φ₁.err φ₂.err⟩

def Stage.subst (σ : Nat → Row) (φ : Stage) : Stage :=
  ⟨Row.subst σ φ.svc, Row.subst σ φ.err⟩

theorem Stage.le_refl (φ : Stage) : φ.le φ :=
  ⟨Row.sub_refl _, Row.sub_refl _⟩

theorem Stage.le_trans {φ₁ φ₂ φ₃ : Stage} (h₁ : φ₁.le φ₂) (h₂ : φ₂.le φ₃) : φ₁.le φ₃ :=
  ⟨Row.sub_trans h₁.1 h₂.1, Row.sub_trans h₁.2 h₂.2⟩

theorem Stage.pure_le (φ : Stage) : Stage.pure.le φ :=
  ⟨Row.none_sub _, Row.none_sub _⟩

theorem Stage.le_pure_iff {φ : Stage} : φ.le Stage.pure ↔ φ = Stage.pure := by
  constructor
  · intro ⟨hs, he⟩
    cases φ with | mk s e =>
    congr 1
    · funext x; exact propext ⟨hs x, False.elim⟩
    · funext x; exact propext ⟨he x, False.elim⟩
  · rintro rfl; exact Stage.le_refl _

theorem Stage.subst_pure (σ : Nat → Row) : Stage.pure.subst σ = Stage.pure := by
  simp [Stage.subst, Row.subst_none]

theorem Stage.le_subst (σ : Nat → Row) {φ₁ φ₂ : Stage} (h : φ₁.le φ₂) :
    (φ₁.subst σ).le (φ₂.subst σ) :=
  ⟨Row.subst_mono h.1, Row.subst_mono h.2⟩

/-- A stage's use of a capture set `C` (of live region atoms `mut s`) commutes
unconditionally with row substitution. -/
def Stage.use (φ : Stage) (caps : Row) : Stage :=
  ⟨Row.union φ.svc caps, φ.err⟩

theorem Stage.use_none (φ : Stage) : φ.use Row.none = φ := by
  cases φ; simp [Stage.use]

theorem Stage.use_pure_none : Stage.pure.use Row.none = Stage.pure := by
  simp [Stage.use]

theorem Stage.use_subst (σ : Nat → Row) (φ : Stage) (caps : Row) :
    (φ.use caps).subst σ = (φ.subst σ).use (Row.subst σ caps) := by
  cases φ; simp [Stage.use, Stage.subst, Row.subst_union]

end Flick.UnifiedEffects
