/-!
# Facts of lists that operations keep (refinements.md §9)

The optimizer drops `List.sort` of a list already in the order of `Ord Int`, and the checker
takes the length of `List.map f xs`, `List.reverse xs` and `List.sort xs` for that of `xs`.
This file states both over lists: what sorting is, that `filter` and `take` keep the order,
and that a list in order is what sorting it gives.
-/

namespace Flick.Refine

/-- In the order of `Ord Int`: no element is after a greater one. -/
abbrev InOrder (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

/-- What `List.sort` of integers gives: the elements of `xs`, in order. For `Int` this names one
list (`sorting_unique`), so no rule of ties is lost: equal elements are the same value. -/
structure Sorts (xs ys : List Int) : Prop where
  perm : ys.Perm xs
  order : InOrder ys

theorem sorting_unique {xs ys zs : List Int} (h : Sorts xs ys) (h' : Sorts xs zs) : ys = zs :=
  (h.perm.trans h'.perm.symm).eq_of_pairwise
    (fun _ _ _ _ hab hba => Int.le_antisymm hab hba) h.order h'.order

/-- What the optimizer reads of an expression: a sort, and a filter or a prefix of such. -/
inductive Kept : List Int → Prop where
  | sort {xs ys} : Sorts xs ys → Kept ys
  | filter {xs} (p : Int → Bool) : Kept xs → Kept (xs.filter p)
  | take {xs} (n : Nat) : Kept xs → Kept (xs.take n)

theorem Kept.order {xs : List Int} (h : Kept xs) : InOrder xs := by
  induction h with
  | sort h => exact h.order
  | filter p _ ih => exact ih.filter p
  | take n _ ih => exact ih.sublist (List.take_sublist n _)

/-- **A repeated sort changes nothing.** Whatever `List.sort` gives of a list a sort left in
order, through any filters and prefixes, is that list. -/
theorem repeated_sort {xs ys : List Int} (h : Kept xs) (hs : Sorts xs ys) : ys = xs :=
  sorting_unique hs ⟨.refl xs, h.order⟩

/-- **The length is kept** by a map, a reversal and a sort. -/
theorem kept_length {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length ∧ xs.reverse.length = xs.length :=
  ⟨List.length_map f, List.length_reverse⟩

theorem Sorts.length {xs ys : List Int} (h : Sorts xs ys) : ys.length = xs.length :=
  h.perm.length_eq

/-- A filter does not keep the length. -/
theorem filter_shortens : ∃ (p : Int → Bool) (xs : List Int), (xs.filter p).length < xs.length :=
  ⟨fun _ => false, [0], by decide⟩

/-- A map does not keep the order where `Int` wraps: `x + 1` of the greatest one is the least. -/
theorem wrapping_reorders :
    ∃ xs : List Int, InOrder xs ∧ ¬ InOrder (xs.map fun x => (x + 1).bmod (2 ^ 32)) :=
  ⟨[0, 2147483647], by decide, by decide⟩

/-- A map does not keep the elements distinct. -/
theorem map_repeats : ∃ (f : Int → Int) (xs : List Int), xs.Nodup ∧ ¬ (xs.map f).Nodup :=
  ⟨fun _ => 0, [0, 1], by decide, by decide⟩

end Flick.Refine
