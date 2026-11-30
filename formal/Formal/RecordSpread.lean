import Formal.RecordOrder

/-!
# Right-biased record spread

Finite field maps describe the result independently of a backend's storage
order. Spreading the right record replaces both the value and type at an
overlapping label. The relation theorem applies in particular to field typing
in the existing region-aware calculus. The final lemmas stage an overwritten
field before its replacement, so dropping its value does not drop evaluation.
-/

namespace Flick.RecordSpread

abbrev Fields (α : Type) := List (Label × α)

/-- The value of the first occurrence of a label in a finite field map. -/
def lookup : Fields α → Label → Option α
  | [], _ => none
  | (key, value) :: rest, label =>
    if key = label then some value else lookup rest label

/-- Remove every occurrence of a label before inserting its replacement. -/
def erase (fields : Fields α) (label : Label) : Fields α :=
  fields.filter fun field => field.1 != label

/-- Right-biased union; field lookup is independent of the input storage order. -/
def overlay (left right : Fields α) : Fields α :=
  right.foldr (fun field rest => field :: erase rest field.1) left

private theorem lookup_erase (fields : Fields α) (gone label : Label) :
    lookup (erase fields gone) label = if gone = label then none else lookup fields label := by
  induction fields with
  | nil => simp [erase, lookup]
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    by_cases hkg : key = gone <;> by_cases hgl : gone = label <;>
      simp_all [erase, lookup]

/-- The last spread selects the value at every overlapping label. -/
theorem lookup_overlay (left right : Fields α) (label : Label) :
    lookup (overlay left right) label =
      (lookup right label).orElse (fun _ => lookup left label) := by
  induction right with
  | nil => simp [overlay, lookup]
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    by_cases h : key = label <;>
      simp_all [overlay, lookup, lookup_erase, List.foldr_cons]

/-- Storage order is irrelevant when both inputs have the same field maps. -/
theorem overlay_congr {left₁ left₂ right₁ right₂ : Fields α}
    (hl : ∀ label, lookup left₁ label = lookup left₂ label)
    (hr : ∀ label, lookup right₁ label = lookup right₂ label) :
    ∀ label, lookup (overlay left₁ right₁) label = lookup (overlay left₂ right₂) label := by
  intro label
  rw [lookup_overlay, lookup_overlay, hl, hr]

/-- Any pointwise relation between values and field types survives the merge. -/
theorem overlay_rel {R : α → β → Prop} {leftValues rightValues : Fields α}
    {leftTypes rightTypes : Fields β}
    (hl : ∀ label, Option.Rel R (lookup leftValues label) (lookup leftTypes label))
    (hr : ∀ label, Option.Rel R (lookup rightValues label) (lookup rightTypes label)) :
    ∀ label, Option.Rel R (lookup (overlay leftValues rightValues) label)
      (lookup (overlay leftTypes rightTypes) label) := by
  intro label
  rw [lookup_overlay, lookup_overlay]
  have h := hr label
  cases hrv : lookup rightValues label <;> cases hrt : lookup rightTypes label <;>
    simp only [hrv, hrt] at h ⊢
  · exact hl label
  · cases h
  · cases h
  · exact h

/-- Field typing retains the winning field's type, including a changed type. -/
theorem overlay_typed {S : Sig} {Ψ : List Ty} {Θ : Facts} {Γ : List Scheme} {φ : Stage}
    {leftValues rightValues : Fields Tm} {leftTypes rightTypes : Fields Ty}
    (hl : ∀ label, Option.Rel (fun value ty => Typ S Ψ Θ Γ value (.ex ty φ))
      (lookup leftValues label) (lookup leftTypes label))
    (hr : ∀ label, Option.Rel (fun value ty => Typ S Ψ Θ Γ value (.ex ty φ))
      (lookup rightValues label) (lookup rightTypes label)) :
    ∀ label, Option.Rel (fun value ty => Typ S Ψ Θ Γ value (.ex ty φ))
      (lookup (overlay leftValues rightValues) label)
      (lookup (overlay leftTypes rightTypes) label) :=
  overlay_rel hl hr

/-- Repeated spreads associate by field lookup, independently of representation. -/
theorem overlay_assoc (first second third : Fields α) (label : Label) :
    lookup (overlay (overlay first second) third) label =
      lookup (overlay first (overlay second third)) label := by
  simp only [lookup_overlay]
  cases lookup third label <;> cases lookup second label <;> rfl

/-- A finite record has at most one occurrence of every label. -/
def Unique : Fields α → Prop
  | [] => True
  | (key, _) :: rest => lookup rest key = none ∧ Unique rest

/-- Every field payload satisfies the given property. -/
def All (P : α → Prop) : Fields α → Prop
  | [] => True
  | (_, value) :: rest => P value ∧ All P rest

private theorem erase_unique {fields : Fields α} (h : Unique fields) (label : Label) :
    Unique (erase fields label) := by
  induction fields with
  | nil => trivial
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    by_cases hkey : key = label
    · simpa [erase, hkey] using ih h.2
    · have kept : lookup (erase rest label) key = none := by
        rw [lookup_erase]
        split <;> simp_all [Unique]
      simpa [erase, hkey, Unique] using And.intro kept (ih h.2)

private theorem erase_all {fields : Fields α} (h : All P fields) (label : Label) :
    All P (erase fields label) := by
  induction fields with
  | nil => trivial
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    by_cases hkey : key = label
    · simpa [erase, hkey] using ih h.2
    · simpa [erase, hkey, All] using And.intro h.1 (ih h.2)

/-- Removing overwritten fields keeps a unique label at every position. -/
theorem overlay_unique {left right : Fields α} (hleft : Unique left) :
    Unique (overlay left right) := by
  induction right with
  | nil => exact hleft
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    change lookup (erase (overlay left rest) key) key = none ∧
      Unique (erase (overlay left rest) key)
    exact ⟨by rw [lookup_erase]; simp, erase_unique ih key⟩

private theorem overlay_all {left right : Fields α} (hl : All P left) (hr : All P right) :
    All P (overlay left right) := by
  induction right with
  | nil => exact hl
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    exact ⟨hr.1, erase_all (ih hr.2) key⟩

/-- Assemble the term spine from fields paired with their types. -/
def term : Fields (Tm × Ty) → Tm
  | [] => .rnil
  | (label, value, _) :: rest => .rcons label value (term rest)

/-- Assemble the matching type spine from those same fields. -/
def type : Fields (Tm × Ty) → Ty
  | [] => .rnil
  | (label, _, ty) :: rest => .rcons label ty (type rest)

private theorem type_isRec (fields : Fields (Tm × Ty)) : (type fields).IsRec := by
  induction fields with
  | nil => trivial
  | cons head rest ih => exact ih

private theorem lookup_none_labels (fields : Fields (Tm × Ty)) (label : Label) :
    lookup fields label = none ↔ label ∉ (type fields).labels := by
  induction fields with
  | nil => simp [lookup, type, Ty.labels]
  | cons head rest ih =>
    rcases head with ⟨key, value, ty⟩
    by_cases h : key = label
    · simp [lookup, type, Ty.labels, h]
    · simp [lookup, type, Ty.labels, h, Ne.symm h, ih]

private theorem record_typ {S : Sig} {Ψ : List Ty} {Θ : Facts} {Γ : List Scheme} {φ : Stage}
    {fields : Fields (Tm × Ty)} (hu : Unique fields)
    (ht : All (fun pair => Typ S Ψ Θ Γ pair.1 (.ex pair.2 φ)) fields) :
    Typ S Ψ Θ Γ (term fields) (.ex (type fields) φ) := by
  induction fields with
  | nil => exact .rnil
  | cons head rest ih =>
    rcases head with ⟨key, value, ty⟩
    exact .rcons (type_isRec rest) ((lookup_none_labels rest key).mp hu.1) ht.1 (ih hu.2 ht.2)

/-- A merged closed record has exactly the winning field types. -/
theorem overlay_record_typ {S : Sig} {Ψ : List Ty} {Θ : Facts} {Γ : List Scheme} {φ : Stage}
    {left right : Fields (Tm × Ty)} (hu : Unique left)
    (hl : All (fun pair => Typ S Ψ Θ Γ pair.1 (.ex pair.2 φ)) left)
    (hr : All (fun pair => Typ S Ψ Θ Γ pair.1 (.ex pair.2 φ)) right) :
    Typ S Ψ Θ Γ (term (overlay left right)) (.ex (type (overlay left right)) φ) :=
  record_typ (overlay_unique hu) (overlay_all hl hr)

/-- A field evaluated first is still evaluated when the second replaces it. -/
def elabOverwritten (label : Label) (first second : Tm) : Tm :=
  .let_ first (.let_ (second.rename (· + 1)) (.rcons label (.var 0) .rnil))

/-- Once the first operand is a value, the next step exposes the second. -/
theorem elabOverwritten_step_after_first {label : Label} {first second : Tm}
    (hfirst : Value first) :
    PHead (elabOverwritten label first second)
      (.let_ second (.rcons label (.var 0) .rnil)) := by
  have h := PHead.let_ (b := .let_ (second.rename (· + 1))
    (.rcons label (.var 0) .rnil)) hfirst
  simpa [elabOverwritten, Tm.subst, liftS, inst, Tm.subst_rename_shift] using h

/-- Staging preserves the store and returns the right value at the field. -/
theorem elabOverwritten_result {root : Roots} {Λ : List Rgn} {μ : List Tm}
    {label : Label} {first second : Tm} (hfirst : Value first) (hsecond : Value second) :
    Steps root (· = .pure) Λ μ (elabOverwritten label first second)
      Λ μ (.rcons label second .rnil) := by
  have firstStep : Step root .pure Λ μ (elabOverwritten label first second)
      (.cfg Λ μ (.let_ second (.rcons label (.var 0) .rnil))) :=
    Step.pure (E := []) (by intro F hF; cases hF) (elabOverwritten_step_after_first hfirst)
  have secondHead : PHead (.let_ second (.rcons label (.var 0) .rnil))
      (.rcons label second .rnil) := by
    simpa [Tm.subst, inst] using (PHead.let_ (b := .rcons label (.var 0) .rnil) hsecond)
  have secondStep : Step root .pure Λ μ (.let_ second (.rcons label (.var 0) .rnil))
      (.cfg Λ μ (.rcons label second .rnil)) :=
    Step.pure (E := []) (by intro F hF; cases hF) secondHead
  exact .step firstStep rfl (.step secondStep rfl .refl)

end Flick.RecordSpread
