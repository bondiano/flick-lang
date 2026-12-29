import Formal.FlatHeap.FlatList
import Formal.FlatHeap.SimDefs

/-!
# Exact Reference Counts of the Flat Heap (`Formal.FlatHeap.Counts`)

`Counted lt h roots` says that the count of every object is the number of
pointers to it: those among `roots`, the values someone outside the heap owns,
and those among the fields of all objects. No pointer leads to a freed object
then, and no object without a pointer to it is left. Adding, freeing and
changing one object keep this (`place_counted`, `alloc_counted`,
`remove_counted`, `set_counted`).
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- The number of pointers to `p` among `vs`. -/
def refs (p : Nat) (vs : List FlatVal) : Nat := vs.countP fun v => v.ptr? == some p

@[simp] theorem refs_nil (p : Nat) : refs p [] = 0 := rfl

theorem refs_cons (p : Nat) (v : FlatVal) (vs : List FlatVal) :
    refs p (v :: vs) = refs p [v] + refs p vs := by
  simp [refs, List.countP_cons, Nat.add_comm]

@[simp] theorem refs_append (p : Nat) (vs ws : List FlatVal) :
    refs p (vs ++ ws) = refs p vs + refs p ws := List.countP_append

theorem refs_move (p : Nat) (v : FlatVal) (vs ws : List FlatVal) :
    refs p (vs ++ v :: ws) = refs p (v :: (vs ++ ws)) := by
  rw [refs_append, refs_cons p v ws, refs_cons p v (vs ++ ws), refs_append]
  omega

theorem refs_ptr (p q : Nat) : refs p [.ptr q] = if p = q then 1 else 0 := by
  by_cases h : p = q
  · simp [refs, FlatVal.ptr?, FlatVal.ptr, h]
  · simp [refs, FlatVal.ptr?, FlatVal.ptr, h, Ne.symm h]

theorem refs_eq_zero {p : Nat} {vs : List FlatVal} (h : ∀ v ∈ vs, v.ptr? ≠ some p) :
    refs p vs = 0 := by
  simpa [refs, List.countP_eq_zero] using h

theorem refs_pos {p : Nat} {v : FlatVal} {vs : List FlatVal} (hv : v ∈ vs)
    (hp : v.ptr? = some p) : 0 < refs p vs :=
  List.countP_pos_iff.mpr ⟨v, hv, by simp [hp]⟩

theorem ptr_of_ptr? {v : FlatVal} {p : Nat} (h : v.ptr? = some p) : v = .ptr p := by
  rcases v with _ | ⟨t, q⟩
  · simp [FlatVal.ptr?] at h
  · cases t <;> simp [FlatVal.ptr?] at h
    rw [h, FlatVal.ptr]

/-- What the header of a flat list says about its words. -/
def FlatPayload.Ok (lt : Nat) : FlatPayload → Prop
  | .flatList hd n ws => hd.Ok lt ∧ ws.length = n * hd.arity
  | _ => True

namespace FlatHeap

/-- The fields of all objects. -/
def edges (h : FlatHeap) : List FlatVal := h.slots.flatMap fun e => e.2.payload.children

/-- `v` is a number or the like, or its object is there. -/
def Live (h : FlatHeap) (v : FlatVal) : Prop := ∀ p, v.ptr? = some p → ∃ s, h.get p = some s

/-- The counts of the heap are exact, with `roots` as the pointers from outside
of it; its addresses are each used once, and its flat lists are well formed. -/
structure Counted (lt : Nat) (h : FlatHeap) (roots : List FlatVal) : Prop where
  keys : (h.slots.map Prod.fst).Nodup
  bound : ∀ e ∈ h.slots, e.1 < h.nextPtr
  exact : ∀ p, h.rcOf p = refs p roots + refs p h.edges
  used : ∀ p s, h.get p = some s → 0 < s.rc
  lists : ∀ p s, h.get p = some s → s.payload.Ok lt

theorem counted_empty (lt : Nat) : Counted lt .empty [] where
  keys := List.nodup_nil
  bound := fun _ he => nomatch he
  exact := fun _ => rfl
  used := fun _ _ hs => nomatch hs
  lists := fun _ _ hs => nomatch hs

/-! ## Reading a changed heap -/

theorem get_place_self (h : FlatHeap) (p : Nat) (s : FlatSlot) : (h.place p s).get p = some s := by
  simp [place, get]

theorem get_place_ne (h : FlatHeap) {p q : Nat} (s : FlatSlot) (hne : q ≠ p) :
    (h.place p s).get q = h.get q := by
  simp [place, get, beq_false_of_ne (Ne.symm hne)]

theorem set_eq_place (h : FlatHeap) (p : Nat) (s : FlatSlot) :
    h.set p s = (h.remove p).place p s := rfl

theorem get_remove_ne (h : FlatHeap) {p q : Nat} (hne : q ≠ p) :
    (h.remove p).get q = h.get q := by
  simp only [remove, get, List.find?_filter]
  congr 2
  funext e
  by_cases he : e.1 = q
  · simp [he, hne]
  · simp [he]

theorem get_remove_self (h : FlatHeap) (p : Nat) : (h.remove p).get p = none := by
  simp only [remove, get, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
  rintro e ⟨-, he⟩
  simpa using he

theorem get_eq_none_iff (h : FlatHeap) (p : Nat) : h.get p = none ↔ p ∉ h.slots.map Prod.fst := by
  simp only [get, Option.map_eq_none_iff, List.find?_eq_none, List.mem_map, not_exists, not_and]
  exact ⟨fun h e he hp => h e he (by simp [hp]), fun h e he hp => h e he (by simpa using hp)⟩

theorem rcOf_eq {h : FlatHeap} {p : Nat} {s : FlatSlot} (hp : h.get p = some s) :
    h.rcOf p = s.rc := by simp [rcOf, hp]

theorem rcOf_congr {h h' : FlatHeap} {p : Nat} (hp : h'.get p = h.get p) :
    h'.rcOf p = h.rcOf p := by simp [rcOf, hp]

/-- The object at `p` has its share of all fields, and the others have the rest. -/
theorem refs_edges {h : FlatHeap} (hk : (h.slots.map Prod.fst).Nodup) {p : Nat} {s : FlatSlot}
    (hp : h.get p = some s) (q : Nat) :
    refs q h.edges = refs q s.payload.children + refs q (h.remove p).edges := by
  obtain ⟨next, slots, allocs⟩ := h
  simp only [get, edges, remove] at *
  induction slots with
  | nil => simp at hp
  | cons e es ih =>
      rw [List.map_cons, List.nodup_cons] at hk
      by_cases he : e.1 = p
      · simp only [List.find?_cons, he, BEq.rfl, Option.map_some, Option.some.injEq] at hp
        have hrest : es.filter (fun e => e.1 != p) = es := List.filter_eq_self.mpr fun x hx => by
          simp only [bne_iff_ne]
          exact fun hxp => hk.1 (List.mem_map.mpr ⟨x, hx, by rw [hxp, he]⟩)
        simp [he, hrest, ← hp]
      · simp only [List.find?_cons, beq_false_of_ne he] at hp
        have := ih hk.2 hp
        simp only [List.flatMap_cons, refs_append, this, List.filter_cons, bne_iff_ne, ne_eq, he,
          not_false_eq_true, ite_true]
        omega

namespace Counted

variable {lt : Nat} {h : FlatHeap} {R R' : List FlatVal}

/-- Only the pointers among the roots matter, not their order. -/
theorem of_refs (hc : Counted lt h R) (hr : ∀ p, refs p R' = refs p R) : Counted lt h R' :=
  { hc with exact := fun p => by rw [hr]; exact hc.exact p }

theorem live_of_refs (hc : Counted lt h R) {p : Nat} (hp : 0 < refs p R + refs p h.edges) :
    ∃ s, h.get p = some s := by
  rw [← hc.exact, rcOf] at hp
  cases hg : h.get p with
  | none => simp [hg] at hp
  | some s => exact ⟨s, rfl⟩

/-- No root points to a freed object. -/
theorem live_root (hc : Counted lt h R) {v : FlatVal} (hv : v ∈ R) : h.Live v := fun _ hp =>
  hc.live_of_refs (Nat.add_pos_left (refs_pos hv hp) _)

/-- No field of an object points to a freed object. -/
theorem live_child (hc : Counted lt h R) {p : Nat} {s : FlatSlot} (hp : h.get p = some s)
    {v : FlatVal} (hv : v ∈ s.payload.children) : h.Live v := fun q hq =>
  hc.live_of_refs (by have := refs_edges hc.keys hp q; have := refs_pos hv hq; omega)

theorem lt_next (hc : Counted lt h R) {p : Nat} {s : FlatSlot} (hp : h.get p = some s) :
    p < h.nextPtr := by
  simp only [get, Option.map_eq_some_iff] at hp
  obtain ⟨e, he, -⟩ := hp
  have := hc.bound e (List.mem_of_find?_eq_some he)
  rwa [show e.1 = p by simpa using List.find?_some he] at this

theorem get_next (hc : Counted lt h R) : h.get h.nextPtr = none := by
  cases hg : h.get h.nextPtr with
  | none => rfl
  | some s => exact absurd (hc.lt_next hg) (Nat.lt_irrefl _)

/-- An object with one owner that is a root has no other pointer to it. -/
theorem sole_owner (hc : Counted lt h (.ptr p :: R)) (h1 : h.rcOf p = 1) :
    refs p R = 0 ∧ refs p h.edges = 0 := by
  have := hc.exact p
  rw [refs_cons, refs_ptr] at this
  simp only [ite_true] at this
  omega

end Counted

/-! ## The steps operations consist of -/

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-- An object at a free address takes the pointers in its fields, and there is
one pointer to it. -/
theorem place_counted {p : Nat} {s : FlatSlot} {cs : List FlatVal} (hc : Counted lt h (cs ++ R))
    (hfree : h.get p = none) (hp : p < h.nextPtr) (hrc : s.rc = 1) (hok : s.payload.Ok lt)
    (hcs : s.payload.children = cs := by rfl) : Counted lt (h.place p s) (.ptr p :: R) where
  keys := List.nodup_cons.mpr ⟨(get_eq_none_iff h p).mp hfree, hc.keys⟩
  bound := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact hc.bound e he
  exact := fun q => by
    have hq := hcs ▸ hc.exact q
    have he : (h.place p s).edges = s.payload.children ++ h.edges := by simp [edges, place]
    rw [refs_append] at hq
    rw [refs_cons, refs_ptr, he, refs_append]
    by_cases hqp : q = p
    · subst hqp
      rw [rcOf, hfree] at hq
      rw [rcOf_eq (get_place_self h q s), hrc, ite_eq_left rfl]
      simp only [Option.map_none, Option.getD_none] at hq
      omega
    · rw [rcOf_congr (get_place_ne h s hqp), hq, ite_eq_right hqp]
      omega
  used := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_place_self] at hq; cases hq; omega
    · rw [get_place_ne h s hqp] at hq; exact hc.used q t hq
  lists := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_place_self] at hq; cases hq; exact hok
    · rw [get_place_ne h s hqp] at hq; exact hc.lists q t hq

/-- A new object takes the pointers in its fields. -/
theorem alloc_counted {kind : ObjKind} {pl : FlatPayload} {cs : List FlatVal}
    (hc : Counted lt h (cs ++ R)) (hok : pl.Ok lt) (hcs : pl.children = cs := by rfl) :
    Counted lt (h.alloc kind pl).1 (.ptr h.nextPtr :: R) :=
  place_counted (h := { h with nextPtr := h.nextPtr + 1 }) (s := ⟨kind, 1, pl⟩)
    { hc with bound := fun e he => Nat.lt_succ_of_lt (hc.bound e he) }
    hc.get_next (Nat.lt_succ_self _) rfl hok hcs

/-- The last owner of an object gets the pointers in its fields. -/
theorem remove_counted {p : Nat} {s : FlatSlot} (hc : Counted lt h (.ptr p :: R))
    (hp : h.get p = some s) (h1 : s.rc = 1) :
    Counted lt (h.remove p) (s.payload.children ++ R) where
  keys := hc.keys.sublist (List.Sublist.map _ List.filter_sublist)
  bound := fun e he => hc.bound e (List.mem_filter.mp he |>.1)
  exact := fun q => by
    have hq := hc.exact q
    have he := refs_edges hc.keys hp q
    rw [refs_cons, refs_ptr] at hq
    rw [refs_append]
    by_cases hqp : q = p
    · subst hqp
      rw [rcOf_eq hp, h1, ite_eq_left rfl] at hq
      rw [rcOf, get_remove_self]
      simp only [Option.map_none, Option.getD_none]
      omega
    · rw [rcOf_congr (get_remove_ne h hqp), hq, ite_eq_right hqp]
      omega
  used := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_remove_self] at hq; cases hq
    · rw [get_remove_ne h hqp] at hq; exact hc.used q t hq
  lists := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_remove_self] at hq; cases hq
    · rw [get_remove_ne h hqp] at hq; exact hc.lists q t hq

/-- Another count or other fields for the object at `p`: the pointers that go
from its fields go to the roots, and the other way round. -/
theorem set_counted {p : Nat} {s s' : FlatSlot} {R' : List FlatVal} (hc : Counted lt h R)
    (hp : h.get p = some s) (hpos : 0 < s'.rc) (hok : s'.payload.Ok lt)
    (hself : s'.rc + refs p s.payload.children + refs p R =
      s.rc + refs p s'.payload.children + refs p R')
    (hother : ∀ q, q ≠ p →
      refs q s.payload.children + refs q R = refs q s'.payload.children + refs q R') :
    Counted lt (h.set p s') R' where
  keys := List.nodup_cons.mpr ⟨(get_eq_none_iff _ p).mp (get_remove_self h p),
    hc.keys.sublist (List.Sublist.map _ List.filter_sublist)⟩
  bound := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hc.lt_next hp
    · exact hc.bound e (List.mem_filter.mp he |>.1)
  exact := fun q => by
    have hq := hc.exact q
    have hold := refs_edges hc.keys hp q
    have he : (h.set p s').edges = s'.payload.children ++ (h.remove p).edges := by
      simp [edges, set, remove]
    rw [he, refs_append]
    by_cases hqp : q = p
    · subst hqp
      rw [rcOf_eq hp] at hq
      rw [rcOf_eq (get_set_self h q s')]
      omega
    · rw [rcOf_congr (get_set_ne h s' hqp), hq]
      have := hother q hqp
      omega
  used := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_set_self] at hq; cases hq; exact hpos
    · rw [get_set_ne h s' hqp] at hq; exact hc.used q t hq
  lists := fun q t hq => by
    by_cases hqp : q = p
    · subst hqp; rw [get_set_self] at hq; cases hq; exact hok
    · rw [get_set_ne h s' hqp] at hq; exact hc.lists q t hq

end FlatHeap

end Flick.FlatHeap
