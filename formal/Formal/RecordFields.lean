import Formal.RecordSpread

/-! Visible field types and the dictionary-passing traversal of a closed record. -/

namespace Flick.RecordFields

open RecordSpread (Fields lookup)

/-- Mapping a field type preserves the result of lookup, including absence. -/
theorem lookup_mapTypes (f : Ty → Ty) (fields : Fields Ty) (label : Label) :
    lookup (fields.map fun (key, ty) => (key, f ty)) label =
      (lookup fields label).map f := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    rcases field with ⟨key, ty⟩
    by_cases h : key = label <;> simp [lookup, h, ih]

/-- The evidence for a field has the predicate's dictionary type at that field. -/
structure Entry (Dict : Ty → Type) where
  label : Label
  ty : Ty
  dict : Dict ty

variable {D : Ty → Type} {α : Type}

/-- Project by the label associated with each dictionary in the supplied order. -/
def visit (f : (ty : Ty) → D ty → Label → Tm → α) (record : Tm) :
    List (Entry D) → Option (List α)
  | [] => some []
  | entry :: rest => do
    let value ← record.field entry.label
    let tail ← visit f record rest
    pure (f entry.ty entry.dict entry.label value :: tail)

/-- Each selected field contributes exactly its own label, value and dictionary.
    In particular an empty record gives the empty list. -/
theorem visit_exact (f : (ty : Ty) → D ty → Label → Tm → α) (record : Tm)
    (plan : List (Entry D)) (value : Entry D → Tm)
    (reads : ∀ entry ∈ plan, record.field entry.label = some (value entry)) :
    visit f record plan =
      some (plan.map fun e => f e.ty e.dict e.label (value e)) := by
  induction plan with
  | nil => rfl
  | cons entry rest ih =>
    simp [visit, reads entry (by simp), ih (fun e he => reads e (by simp [he]))]

/-- Changing the record's storage order preserves the visitor's ordered results. -/
theorem visit_congr {first second : Tm} (f : (ty : Ty) → D ty → Label → Tm → α) (plan : List (Entry D))
    (same : RecEquiv first second) : visit f first plan = visit f second plan := by
  induction plan with
  | nil => rfl
  | cons entry rest ih => simp only [visit, same.field entry.label, ih]

end Flick.RecordFields
