/-!
# The Words of a Flat List (`Formal.FlatHeap.ItemWords`)

A flat list keeps the fields of its items side by side: item `i` of a list
whose items have `k` words each is the words `[i * k, i * k + k)`
(`itemAt`). These are the facts about words alone, with no heap: an item is
where it was put, a put changes no other item, appended words are the items of
both lists, and taking a list apart and putting it together again changes
nothing (`chunks`, `List.flatten`).
-/

namespace Flick.FlatHeap

variable {α : Type}

/-- The words `[i * k, i * k + k)`: item `i` of a list whose items have `k`
words. -/
def itemAt (k : Nat) (ws : List α) (i : Nat) : List α := (ws.drop (i * k)).take k

/-- The words of a list after `item` took the place of its item `i`. -/
def putAt (k : Nat) (ws : List α) (i : Nat) (item : List α) : List α :=
  ws.take (i * k) ++ item ++ ws.drop (i * k + k)

/-- The first `n` items of `k` words each. -/
def chunks (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | n + 1, ws => ws.take k :: chunks k n (ws.drop k)

theorem chunks_length (k n : Nat) (ws : List α) : (chunks k n ws).length = n := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

/-- The `i`-th of the items is the words `itemAt` names. -/
theorem chunks_getElem? {k n i : Nat} (ws : List α) (hi : i < n) :
    (chunks k n ws)[i]? = some (itemAt k ws i) := by
  induction n generalizing ws i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [chunks, itemAt]
      | succ i =>
          rw [chunks, List.getElem?_cons_succ, ih (ws.drop k) (Nat.lt_of_succ_lt_succ hi),
            itemAt, itemAt, List.drop_drop, Nat.succ_mul, Nat.add_comm k]

private theorem fits_words {k n i len : Nat} (hl : len = n * k) (hi : i < n) :
    i * k + k ≤ len := by
  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  omega

theorem itemAt_length {k n i : Nat} {ws : List α} (hl : ws.length = n * k) (hi : i < n) :
    (itemAt k ws i).length = k := by
  have := fits_words hl hi
  simp only [itemAt, List.length_take, List.length_drop]
  omega

/-- Every word of an item is a word of the list. -/
theorem mem_of_mem_chunks {k n : Nat} {ws it : List α} (h : it ∈ chunks k n ws) :
    ∀ w ∈ it, w ∈ ws := by
  induction n generalizing ws with
  | zero => simp [chunks] at h
  | succ n ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact fun w hw => List.mem_of_mem_take hw
      · exact fun w hw => List.mem_of_mem_drop (ih h w hw)

/-- All items have `k` words. -/
theorem length_of_mem_chunks {k n : Nat} {ws it : List α} (hl : ws.length = n * k)
    (h : it ∈ chunks k n ws) : it.length = k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  rw [chunks_length] at hi
  have := chunks_getElem? (k := k) ws hi
  rw [List.getElem?_eq_getElem (by rw [chunks_length]; exact hi)] at this
  rw [Option.some.inj this]
  exact itemAt_length hl hi

/-- Taking a list apart loses no word. -/
theorem flatten_chunks {k n : Nat} {ws : List α} (hl : ws.length = n * k) :
    (chunks k n ws).flatten = ws := by
  induction n generalizing ws with
  | zero => simpa [chunks, eq_comm] using hl
  | succ n ih =>
      rw [Nat.succ_mul] at hl
      simp [chunks, ih (ws := ws.drop k) (by simp [hl])]

/-- The items of items put side by side are those items. -/
theorem chunks_flatten {k : Nat} {items : List (List α)} (hk : ∀ it ∈ items, it.length = k) :
    chunks k items.length items.flatten = items := by
  induction items with
  | nil => rfl
  | cons it items ih =>
      have hit := hk it List.mem_cons_self
      simp only [List.length_cons, List.flatten_cons, chunks]
      rw [← hit, List.take_left, List.drop_left, hit, ih fun x hx => hk x (List.mem_cons_of_mem _ hx)]

theorem flatten_length {k : Nat} {items : List (List α)} (hk : ∀ it ∈ items, it.length = k) :
    items.flatten.length = items.length * k := by
  induction items with
  | nil => simp
  | cons it items ih =>
      simp [ih fun x hx => hk x (List.mem_cons_of_mem _ hx), hk it List.mem_cons_self,
        Nat.succ_mul, Nat.add_comm]

/-- Item `i` of items put side by side is the `i`-th item. -/
theorem itemAt_flatten {k i : Nat} {items : List (List α)} (hk : ∀ it ∈ items, it.length = k)
    (hi : i < items.length) : itemAt k items.flatten i = items[i] := by
  have := chunks_getElem? (k := k) items.flatten hi
  rw [chunks_flatten hk, List.getElem?_eq_getElem hi] at this
  exact (Option.some.inj this).symm

theorem putAt_length {k n i : Nat} {ws item : List α} (hl : ws.length = n * k) (hi : i < n)
    (hit : item.length = k) : (putAt k ws i item).length = ws.length := by
  have := fits_words hl hi
  simp only [putAt, List.length_append, List.length_take, List.length_drop]
  omega

/-- The words of the items before `i`, of item `i`, and of those after it. -/
theorem split_at_item (k i : Nat) (ws : List α) :
    ws = ws.take (i * k) ++ itemAt k ws i ++ ws.drop (i * k + k) := by
  rw [itemAt, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The words of two lists after each other are the items of both. -/
theorem chunks_append {k n m : Nat} {ws us : List α} (hl : ws.length = n * k) :
    chunks k (n + m) (ws ++ us) = chunks k n ws ++ chunks k m us := by
  induction n generalizing ws with
  | zero =>
      have : ws = [] := by simpa using hl
      simp [chunks, this]
  | succ n ih =>
      rw [Nat.succ_mul] at hl
      rw [Nat.succ_add, chunks, chunks, List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega), ih (by simp [hl]), List.cons_append]

/-- Putting an item changes that item and no other. -/
theorem chunks_putAt {k n i : Nat} {ws item : List α} (hl : ws.length = n * k) (hi : i < n)
    (hit : item.length = k) :
    chunks k n (putAt k ws i item) = (chunks k n ws).set i item := by
  have hw := fits_words hl hi
  have hn : n = i + (1 + (n - i - 1)) := by omega
  have hpre : (ws.take (i * k)).length = i * k := by simp; omega
  have hset : ∀ (a c : List (List α)) (b : List α), a.length = i →
      (a ++ ([b] ++ c)).set i item = a ++ ([item] ++ c) := by
    rintro a c b rfl
    simp
  have hone : ∀ it : List α, it.length = k → chunks k 1 it = [it] := fun it h => by
    simp [chunks, List.take_of_length_le (Nat.le_of_eq h)]
  conv => rhs; rw [split_at_item k i ws]
  rw [putAt, hn, List.append_assoc, List.append_assoc, chunks_append hpre,
    chunks_append (n := 1) (by omega), chunks_append hpre,
    chunks_append (n := 1) (by rw [itemAt_length hl hi]; omega), hone _ hit,
    hone _ (itemAt_length hl hi), hset _ _ _ (chunks_length _ _ _)]

/-- An item is where it was put. -/
theorem itemAt_putAt_self {k n i : Nat} {ws item : List α} (hl : ws.length = n * k) (hi : i < n)
    (hit : item.length = k) : itemAt k (putAt k ws i item) i = item := by
  have h := chunks_getElem? (k := k) (putAt k ws i item) hi
  rw [chunks_putAt hl hi hit, List.getElem?_set_self (by rw [chunks_length]; exact hi)] at h
  exact (Option.some.inj h).symm

/-- A put leaves the other items alone. -/
theorem itemAt_putAt_ne {k n i j : Nat} {ws item : List α} (hl : ws.length = n * k) (hi : i < n)
    (hj : j < n) (hit : item.length = k) (hne : j ≠ i) :
    itemAt k (putAt k ws i item) j = itemAt k ws j := by
  have h := chunks_getElem? (k := k) (putAt k ws i item) hj
  rw [chunks_putAt hl hi hit, List.getElem?_set_ne (Ne.symm hne), chunks_getElem? _ hj] at h
  exact (Option.some.inj h).symm

/-- Turning a list into one of objects happens in its own block: when the
pointers of the first `i` items are already in the words after the header, the
words of item `i`, which follow the two words of the header of the items, are
still there. -/
theorem box_in_place_reads {k i : Nat} (hk : 0 < k) (d₀ d₁ : α) (ws ptrs : List α)
    (hp : ptrs.length = i) :
    (((ptrs ++ (d₀ :: d₁ :: ws).drop i).drop 2).drop (i * k)).take k = itemAt k ws i := by
  have : i ≤ 2 + i * k := by have := Nat.le_mul_of_pos_right i hk; omega
  rw [List.drop_drop, List.drop_append, hp, List.drop_of_length_le (by omega), List.nil_append,
    List.drop_drop, Nat.add_sub_cancel' this, ← List.drop_drop]
  rfl

end Flick.FlatHeap
