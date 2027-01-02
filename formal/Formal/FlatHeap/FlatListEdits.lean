import Formal.FlatHeap.FlatListBox

/-!
# Taking Items out of a List (`Formal.FlatHeap.FlatListEdits`)

Code that maps a list with one owner takes each item out and puts another in
its place (`Formal.FlatHeap.FlatListPut`). `takeItem_ok` says that the item
taken is the one the list had, that the counts stay exact, that the owners of
all other values see the same data as before, and that only item `i` of the list
changes. The object of an earlier item can hold the next one: its fields are
unit values then, so writing over them loses no pointer (`Blank`).
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

theorem refs_replicate_unit (q k : Nat) : refs q (List.replicate k .unit) = 0 :=
  refs_eq_zero fun v hv => by rw [List.eq_of_mem_replicate hv]; exact fun e => nomatch e

theorem refs_putAt (q k i : Nat) (ws item : List FlatVal) :
    refs q (putAt k ws i item) + refs q (itemAt k ws i) = refs q ws + refs q item := by
  conv => rhs; rw [split_at_item k i ws]
  simp only [putAt, refs_append]
  omega

theorem refs_set {q i : Nat} {vs : List FlatVal} (hi : i < vs.length) (v : FlatVal) :
    refs q (vs.set i v) + refs q [vs.getD i .unit] = refs q vs + refs q [v] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w vs ih =>
      cases i with
      | zero => simp only [List.set_cons_zero, List.getD_cons_zero, refs_cons q _ vs]; omega
      | succ i =>
          have := ih (Nat.lt_of_succ_lt_succ hi)
          rw [List.set_cons_succ, List.getD_cons_succ, refs_cons q w, refs_cons q w vs]
          omega

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-- The list at `p` has one owner and `len` items. -/
def OwnList (h : FlatHeap) (p len : Nat) : Prop := h.rcOf p = 1 ∧ h.lenOf (.ptr p) = len

/-- The fields of `v`, if it has any, are no pointers. -/
def Blank (h : FlatHeap) (v : FlatVal) : Prop := ∀ w ∈ h.fieldsOf v, w.ptr? = none

theorem blank_scalar (h : FlatHeap) {v : FlatVal} (hv : v.ptr? = none) : h.Blank v := by
  simp [Blank, fieldsOf, payloadOf, hv]

theorem keeps_scalars {h' : FlatHeap} {vs : List FlatVal} (hv : ∀ v ∈ vs, v.ptr? = none) :
    Keeps lt h h' vs := fun v hvs n => by
  cases n with
  | zero => rfl
  | succ n => rw [view_scalar (hv v hvs), view_scalar (hv v hvs)]

theorem Keeps.append {h' : FlatHeap} {vs ws : List FlatVal} (a : Keeps lt h h' vs)
    (b : Keeps lt h h' ws) : Keeps lt h h' (vs ++ ws) := fun v hv =>
  (List.mem_append.mp hv).elim (a v) (b v)

/-- The only owner of a list can have its words. -/
theorem open_ok {p : Nat} {s : FlatSlot} (hc : Counted lt h (.ptr p :: R)) (h1 : h.rcOf p = 1)
    (hs : h.get p = some s) :
    Counted lt (h.remove p) (s.payload.children ++ R) ∧
    Keeps lt h (h.remove p) (s.payload.children ++ R) ∧ (h.remove p).get p = none ∧
    p < (h.remove p).nextPtr := by
  have ha : (h.takeApart (.ptr p)).1 = h.remove p := by
    simp [takeApart, FlatVal.ptr, FlatVal.ptr?, h1]
  have hk := takeApart_keeps hc
  rw [ha, fieldsOf_ptr hs] at hk
  exact ⟨remove_counted hc hs (by rw [← rcOf_eq hs]; exact h1), hk, get_remove_self h p,
    hc.lt_next hs⟩

/-- An object that takes the values `cs` at a free address. -/
theorem close_ok {p : Nat} {kind : ObjKind} {pl : FlatPayload} {cs : List FlatVal}
    (hc : Counted lt h (cs ++ R)) (hfree : h.get p = none) (hp : p < h.nextPtr) (hok : pl.Ok lt)
    (hcs : pl.children = cs := by rfl) :
    Counted lt (h.place p ⟨kind, 1, pl⟩) (.ptr p :: R) ∧
    Keeps lt h (h.place p ⟨kind, 1, pl⟩) (cs ++ R) ∧
    (h.place p ⟨kind, 1, pl⟩).get p = some ⟨kind, 1, pl⟩ :=
  ⟨place_counted hc hfree hp rfl hok hcs,
    fun v hv n => place_keeps hc hfree hp rfl hok hcs n v (hc.live_root hv), get_place_self h p _⟩

theorem ownList_of_get {p len : Nat} {s : FlatSlot} (hs : h.get p = some s) (h1 : s.rc = 1)
    (hl : s.payload.len = len) : h.OwnList p len :=
  ⟨by rw [rcOf_eq hs, h1], by simp [lenOf, payloadOf_ptr hs, hl]⟩

theorem ptr_ne_of_owner {p : Nat} {v : FlatVal} (hc : Counted lt h (.ptr p :: R))
    (h1 : h.rcOf p = 1) (hv : v ∈ R) : v.ptr? ≠ some p := fun e => by
  have := (hc.sole_owner h1).1
  have := refs_pos hv e
  omega

theorem usable_some {hd : ItemHeader} {v : FlatVal} (hu : h.usable lt hd v = true) :
    ∃ q, v = .ptr q ∧ h.rcOf q = 1 ∧ h.headerOf lt v = some hd := by
  cases hv : v.ptr? with
  | none => simp [usable, hv] at hu
  | some q => exact ⟨q, ptr_of_ptr? hv, by simpa [usable, hv] using hu⟩

theorem payloadOf_congr {h' : FlatHeap} {v : FlatVal}
    (hg : ∀ q, v.ptr? = some q → h'.get q = h.get q) : h'.payloadOf v = h.payloadOf v := by
  cases hv : v.ptr? with
  | none => simp [payloadOf, hv]
  | some q => simp [payloadOf, hv, hg q hv]

theorem Blank.congr {h' : FlatHeap} {v : FlatVal} (hb : h.Blank v)
    (hp : h'.payloadOf v = h.payloadOf v) : h'.Blank v := by
  unfold Blank fieldsOf at *
  rwa [hp]

/-- An object for an item: the item is what its fields were, and the spare
object is used up or as it was. No pointer is lost when the words of the spare
object are overwritten, as they are none. -/
theorem fillObject_ok {hd : ItemHeader} {item : List FlatVal} {spare : FlatVal}
    (hc : Counted lt h (item ++ spare :: R)) (hb : h.Blank spare) (hok : hd.Ok lt) :
    Counted lt (h.fillObject lt hd item spare).1
      ((h.fillObject lt hd item spare).2.1 :: (h.fillObject lt hd item spare).2.2 :: R) ∧
    (h.fillObject lt hd item spare).1.Blank (h.fillObject lt hd item spare).2.2 ∧
    Keeps lt h (h.fillObject lt hd item spare).1 (item ++ R) ∧
    (∀ p s, .ptr p ∈ R → h.get p = some s →
      (h.fillObject lt hd item spare).1.get p = some s) ∧
    ∀ n, (h.fillObject lt hd item spare).1.view lt n (h.fillObject lt hd item spare).2.1 =
      h.itemData lt hd n item := by
  have hch := hd.children_payload item
  unfold fillObject
  split
  · rename_i hu
    obtain ⟨q, rfl, h1, -⟩ := usable_some hu
    have hc' : Counted lt h (.ptr q :: (item ++ R)) := hc.of_refs fun p => (refs_move p _ _ _).symm
    obtain ⟨s, hs⟩ := hc'.live_root List.mem_cons_self q rfl
    obtain ⟨hc₁, hk₁, hfree, hlt⟩ := open_ok hc' h1 hs
    have ha : (h.takeApart (.ptr q)).1 = h.remove q := by
      simp [takeApart, FlatVal.ptr, FlatVal.ptr?, h1]
    rw [ha, show (FlatVal.ptr q).ptr?.getD 0 = q from rfl]
    have hzero : ∀ p, refs p s.payload.children = 0 := fun p =>
      refs_eq_zero fun w hw => by rw [hb w (by rwa [fieldsOf_ptr hs])]; simp
    obtain ⟨hc₂, hk₂, hg⟩ := close_ok (kind := hd.kind) (pl := hd.payload item)
      (hc₁.of_refs (R' := item ++ R) fun p => by simp only [refs_append, hzero]; omega) hfree hlt
      (hd.payload_ok lt item) hch
    have hk := hk₁.right.trans hk₂
    refine ⟨hc₂.of_refs fun p => ?_, blank_scalar _ rfl, hk, fun p t hp ht => ?_, fun n => ?_⟩
    · have : refs p (.unit :: R) = refs p R := by
        rw [refs_cons, show refs p [.unit] = 0 from refs_replicate_unit p 1, Nat.zero_add]
      rw [refs_cons, this, ← refs_cons]
    · have hne : p ≠ q := fun e =>
        ptr_ne_of_owner hc' h1 (List.mem_append_right item hp) (by rw [e]; rfl)
      rw [get_place_ne _ _ hne, get_remove_ne h hne]
      exact ht
    · exact (view_item hg rfl hok n).trans (itemData_keeps hk.left hd n)
  · have hk := alloc_keeps (kind := hd.kind) hc (hd.payload_ok lt item) hch
    have hkR : Keeps lt h _ (item ++ spare :: R) := fun v hv n => hk n v (hc.live_root hv)
    have old : ∀ p s, h.get p = some s → (h.alloc hd.kind (hd.payload item)).1.get p = some s :=
      fun p s hs => by rw [get_alloc_ne h _ _ (Nat.ne_of_lt (hc.lt_next hs))]; exact hs
    refine ⟨alloc_counted hc (hd.payload_ok lt item) hch, hb.congr (payloadOf_congr fun q hq => ?_),
      hkR.mono fun v hv => ?_, fun p s _ => old p s, fun n => ?_⟩
    · obtain ⟨s, hs⟩ := hc.live_root (List.mem_append_right _ List.mem_cons_self) q hq
      rw [old q s hs, hs]
    · simp only [List.mem_append, List.mem_cons] at hv ⊢
      exact hv.imp_right .inr
    · exact (view_item (get_alloc_self h _ _) rfl hok n).trans (itemData_keeps hkR.left hd n)

/-- A list that is not flat has as many items as fields, and stands for what
they do. -/
theorem ordinary_list {p : Nat} {s : FlatSlot} (hs : h.get p = some s)
    (hne : ∀ hd n ws, h.payloadOf (.ptr p) ≠ some (.flatList hd n ws)) :
    h.lenOf (.ptr p) = (h.fieldsOf (.ptr p)).length ∧
    ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
      ds = (h.fieldsOf (.ptr p)).map (h.view lt n) := by
  rw [payloadOf_ptr hs] at hne
  rw [fieldsOf_ptr hs, lenOf, payloadOf_ptr hs]
  simp only [view_ptr hs, Option.map_some, Option.getD_some]
  cases hpl : s.payload with
  | flatList hd n ws => exact absurd (by rw [hpl]) (hne hd n ws)
  | tagged tid ord fs lay =>
      refine ⟨rfl, fun n ds hds => ?_⟩
      simp only [FlatPayload.data] at hds
      split at hds <;> cases hds
      rfl
  | _ => exact ⟨rfl, fun n ds hds => by simp [FlatPayload.data] at hds⟩

private theorem takeObject_ok {p len i : Nat} {spare : FlatVal}
    (hc : Counted lt h (.ptr p :: spare :: R)) (hp : h.OwnList p len) (hi : i < len)
    (hb : h.Blank spare) (hne : ∀ hd n ws, h.payloadOf (.ptr p) ≠ some (.flatList hd n ws)) :
    Counted lt (h.takeObject lt p i)
      (.ptr p :: (h.fieldsOf (.ptr p)).getD i .unit :: spare :: R) ∧
    (h.takeObject lt p i).OwnList p len ∧ (h.takeObject lt p i).Blank spare ∧
    Keeps lt h (h.takeObject lt p i) R ∧
    ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
      (∃ hole, (h.takeObject lt p i).view lt (n + 1) (.ptr p) = .list (ds.set i hole)) ∧
      ∀ d, ds[i]? = some d →
        (h.takeObject lt p i).view lt n ((h.fieldsOf (.ptr p)).getD i .unit) = d := by
  obtain ⟨h1, hlen⟩ := hp
  obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p rfl
  obtain ⟨hc₀, hk₀, hfree, hlt⟩ := open_ok hc h1 hs
  obtain ⟨hl, hview⟩ := ordinary_list (lt := lt) hs hne
  unfold takeObject
  rw [← fieldsOf_ptr hs] at hc₀ hk₀
  revert hc₀ hk₀ hl hview
  generalize h.fieldsOf (.ptr p) = items
  intro hc₀ hk₀ hl hview
  have hi' : i < items.length := by omega
  have hget : items.getD i .unit ∈ items := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact List.getElem_mem hi'
  have hc₀' : Counted lt (h.remove p)
      (items.set i .unit ++ items.getD i .unit :: spare :: R) := hc₀.of_refs fun q => by
    have := refs_set (q := q) hi' .unit
    rw [show refs q [.unit] = 0 from refs_replicate_unit q 1] at this
    rw [refs_append, refs_cons, refs_append]
    omega
  obtain ⟨hc₁, -, hg⟩ := close_ok (kind := .tagged) (pl := ordList lt (items.set i .unit))
    hc₀' hfree hlt (ordList_ok lt _)
  have hk := hk₀.trans fun v hv n => place_keeps (s := ⟨.tagged, 1, ordList lt (items.set i .unit)⟩)
    hc₀' hfree hlt rfl (ordList_ok lt _) rfl n v (hc₀.live_root hv)
  refine ⟨hc₁, ownList_of_get hg rfl
      (by simp [ordList, FlatPayload.len, FlatPayload.children]; omega),
    hb.congr (payloadOf_congr fun q hq => ?_), hk.right.mono fun _ => List.mem_cons_of_mem _,
    fun n ds hds => ?_⟩
  · have hq' : q ≠ p := fun e => ptr_ne_of_owner hc h1 List.mem_cons_self (e ▸ hq)
    rw [get_place_ne _ _ hq', get_remove_ne h hq']
  · obtain rfl := hview n ds hds
    refine ⟨⟨_, by rw [view_ordinary hg rfl, List.map_set, hk.left.map n]⟩, fun d hd => ?_⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem hi'] at hd
    cases hd
    rw [hk.left _ hget n, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl

/-- **Taking an item out.** The only owner of a list gets item `i` in an object
of its own; the list keeps its length and all other items. -/
theorem takeItem_ok {p len i : Nat} {spare : FlatVal} (hc : Counted lt h (.ptr p :: spare :: R))
    (hp : h.OwnList p len) (hi : i < len) (hb : h.Blank spare) :
    Counted lt (h.takeItem lt p i spare).1
      (.ptr p :: (h.takeItem lt p i spare).2.1 :: (h.takeItem lt p i spare).2.2 :: R) ∧
    (h.takeItem lt p i spare).1.OwnList p len ∧
    (h.takeItem lt p i spare).1.Blank (h.takeItem lt p i spare).2.2 ∧
    Keeps lt h (h.takeItem lt p i spare).1 R ∧
    ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
      (∃ hole, (h.takeItem lt p i spare).1.view lt (n + 1) (.ptr p) = .list (ds.set i hole)) ∧
      ∀ d, ds[i]? = some d →
        (h.takeItem lt p i spare).1.view lt n (h.takeItem lt p i spare).2.1 = d := by
  obtain ⟨h1, hlen⟩ := hp
  obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p rfl
  obtain ⟨hc₀, hk₀, hfree, hlt⟩ := open_ok hc h1 hs
  simp only [lenOf, payloadOf_ptr hs, Option.map_some, Option.getD_some] at hlen
  unfold takeItem
  rw [payloadOf_ptr hs]
  cases hpl : s.payload with
  | flatList hd k ws =>
      rw [hpl] at hlen
      obtain rfl : k = len := hlen
      obtain ⟨hok, hwl⟩ : (FlatPayload.flatList hd k ws).Ok lt := hpl ▸ hc.lists p s hs
      rw [hpl] at hc₀ hk₀
      simp only [FlatPayload.children] at hc₀ hk₀
      have hhole : (List.replicate hd.arity FlatVal.unit).length = hd.arity := by simp
      have hunits : ∀ v ∈ List.replicate hd.arity FlatVal.unit, v.ptr? = none := fun v hv => by
        rw [List.eq_of_mem_replicate hv]; rfl
      have hc₀' : Counted lt (h.remove p) (putAt hd.arity ws i (List.replicate hd.arity .unit) ++
          (itemAt hd.arity ws i ++ spare :: R)) := hc₀.of_refs fun q => by
        have := refs_putAt q hd.arity i ws (List.replicate hd.arity .unit)
        rw [refs_replicate_unit] at this
        simp only [refs_append]
        omega
      have hok' : (FlatPayload.flatList hd k
          (putAt hd.arity ws i (List.replicate hd.arity .unit))).Ok lt :=
        ⟨hok, by rw [putAt_length hwl hi hhole, hwl]⟩
      obtain ⟨hc₁, hk₁, hg₁⟩ := close_ok (kind := .flatList) hc₀' hfree hlt hok'
      have hsub : ∀ w ∈ itemAt hd.arity ws i, w ∈ ws := fun w hw =>
        List.mem_of_mem_drop (List.mem_of_mem_take hw)
      have hput : ∀ w ∈ putAt hd.arity ws i (List.replicate hd.arity .unit),
          w ∈ ws ∨ w ∈ List.replicate hd.arity FlatVal.unit := fun w hw => by
        simp only [putAt, List.mem_append] at hw
        exact hw.elim (·.elim (.inl ∘ List.mem_of_mem_take) .inr) (.inl ∘ List.mem_of_mem_drop)
      have hk₁' : Keeps lt h _ (ws ++ spare :: R) := hk₀.trans fun v hv n =>
        place_keeps (s := ⟨.flatList, 1, _⟩) hc₀' hfree hlt rfl hok' rfl n v (hc₀.live_root hv)
      have hb₁ : ((h.remove p).place p ⟨.flatList, 1, .flatList hd k
          (putAt hd.arity ws i (List.replicate hd.arity .unit))⟩).Blank spare := by
        refine hb.congr (payloadOf_congr fun q hq => ?_)
        have hne : q ≠ p := fun e => ptr_ne_of_owner hc h1 List.mem_cons_self (e ▸ hq)
        rw [get_place_ne _ _ hne, get_remove_ne h hne]
      simp only
      revert hc₁ hk₁ hg₁ hk₁' hb₁
      generalize (h.remove p).place p ⟨.flatList, 1, .flatList hd k
        (putAt hd.arity ws i (List.replicate hd.arity .unit))⟩ = h₁
      intro hc₁ hk₁ hg₁ hk₁' hb₁
      obtain ⟨hc₂, hb₂, hk₂, old, hv⟩ := fillObject_ok (R := .ptr p :: R) (hd := hd)
        (item := itemAt hd.arity ws i) (hc₁.of_refs fun q => by
          rw [refs_append, refs_cons q spare, refs_cons q _ R, refs_cons q _ (_ ++ _), refs_append,
            refs_cons q spare R]
          omega) hb₁ hok
      have hg₂ := old p _ List.mem_cons_self hg₁
      refine ⟨hc₂.of_refs fun q => ?_, ownList_of_get hg₂ rfl rfl, hb₂,
        (hk₁'.right.mono fun _ => List.mem_cons_of_mem _).trans
          (hk₂.right.mono fun _ => List.mem_cons_of_mem _), fun n ds hds => ?_⟩
      · rw [refs_cons, refs_cons q _ (_ :: R), refs_cons q _ R, refs_cons q _ (_ :: .ptr p :: R),
          refs_cons q _ (.ptr p :: R), refs_cons q (.ptr p) R]
        omega
      · rw [view_flat hs hpl] at hds
        cases hds
        refine ⟨⟨h.itemData lt hd n (List.replicate hd.arity .unit), ?_⟩, fun d hd' => ?_⟩
        · rw [hk₂.right (.ptr p) List.mem_cons_self, view_flat hg₁ rfl]
          have hkp : Keeps lt h h₁ (putAt hd.arity ws i (List.replicate hd.arity .unit)) :=
            (hk₁'.left.append (keeps_scalars hunits)).mono fun w hw =>
              List.mem_append.mpr (hput w hw)
          rw [List.map_congr_left fun fs hfs =>
            itemData_keeps (hkp.mono (mem_of_mem_chunks hfs)) hd n, chunks_putAt hwl hi hhole,
            List.map_set]
        · rw [List.getElem?_map, chunks_getElem? ws hi] at hd'
          cases hd'
          rw [hv n]
          exact itemData_keeps (hk₁'.left.mono hsub) hd n
  | _ => exact takeObject_ok hc ⟨h1, by simp [lenOf, payloadOf_ptr hs, hlen]⟩ hi hb (by
      simp [payloadOf_ptr hs, hpl])

end FlatHeap

end Flick.FlatHeap
