import Formal.FlatHeap.Data

/-!
# Building and Reading Flat Lists (`Formal.FlatHeap.FlatListSim`)

Each theorem says of one operation that the counts stay exact, that the owners
of all other values `R` see the same data as before, and what data the result
is: `makeList_ok` for building a list from its items, and `readItem_ok` for
reading an item. `dropVal_flatList` says what the end of a flat list releases.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

theorem FlatPayload.header_some {lt : Nat} {pl : FlatPayload} {hd : ItemHeader}
    (h : pl.header lt = some hd) :
    pl = hd.payload pl.children ∧ pl.children.length = hd.arity ∧ hd.Ok lt := by
  cases pl with
  | tagged tid ord fs lay =>
      cases lay with
      | some _ => simp [header] at h
      | none =>
          simp only [header, Option.ite_none_right_eq_some, Option.some.injEq] at h
          obtain ⟨⟨hne, h1, h8⟩, rfl⟩ := h
          exact ⟨rfl, rfl, h1, h8, fun _ _ e => hne (ItemHeader.tagged.inj e).1⟩
  | record sid fs =>
      simp only [header, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨h1, h8⟩, rfl⟩ := h
      exact ⟨rfl, rfl, h1, h8, fun _ _ e => ItemHeader.noConfusion e⟩
  | _ => simp [header] at h

theorem ordList_ok (lt : Nat) (items : List FlatVal) : (ordList lt items).Ok lt := trivial

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-- An object that fits into a list with this header, and its fields. -/
theorem headerOf_some {v : FlatVal} {hd : ItemHeader} (hv : h.headerOf lt v = some hd) :
    ∃ p s, v = .ptr p ∧ h.get p = some s ∧ s.payload = hd.payload (h.fieldsOf v) ∧
      (h.fieldsOf v).length = hd.arity ∧ hd.Ok lt := by
  simp only [headerOf, payloadOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
  obtain ⟨_, ⟨p, hp, s, hs, rfl⟩, hh⟩ := hv
  obtain rfl := ptr_of_ptr? hp
  have := FlatPayload.header_some hh
  rw [fieldsOf_ptr hs]
  exact ⟨p, s, rfl, hs, this⟩

/-- An object that fits is the data its fields are as an item. -/
theorem view_fitting {v : FlatVal} {hd : ItemHeader} (hv : h.headerOf lt v = some hd) (n : Nat) :
    h.view lt n v = h.itemData lt hd n (h.fieldsOf v) := by
  obtain ⟨p, s, rfl, hs, he, -, hok⟩ := headerOf_some hv
  exact view_item hs he hok n

theorem sharedHeader_some {sole : Nat → Bool} {items : List FlatVal} {hd : ItemHeader}
    (hh : h.sharedHeader lt sole items = some hd) : ∀ v ∈ items, h.headerOf lt v = some hd := by
  cases items with
  | nil => simp [sharedHeader] at hh
  | cons v vs =>
      simp only [sharedHeader, Option.filter_eq_some_iff, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hh
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hh.1
      · exact hh.2.2 w hw

/-- The fields of an object that is there are there. -/
theorem Counted.live_field (hc : Counted lt h R) {v w : FlatVal} (hw : w ∈ h.fieldsOf v) :
    h.Live w := by
  simp only [fieldsOf, payloadOf] at hw
  cases hvp : v.ptr? with
  | none => simp [hvp] at hw
  | some p =>
      cases hs : h.get p with
      | none => simp [hvp, hs] at hw
      | some s => exact hc.live_child hs (by simpa [hvp, hs] using hw)

/-- An object that stays keeps its payload. -/
theorem payloadOf_within {h' : FlatHeap} (hw : Within h' h) {v : FlatVal} (hl : h'.Live v) :
    h'.payloadOf v = h.payloadOf v := by
  cases hvp : v.ptr? with
  | none => simp [payloadOf, hvp]
  | some p =>
      obtain ⟨s', hs'⟩ := hl p hvp
      obtain ⟨s, hs, he⟩ := hw p s' hs'
      simp [payloadOf, hvp, hs, hs', he]

theorem fieldsOf_within {h' : FlatHeap} (hw : Within h' h) {v : FlatVal} (hl : h'.Live v) :
    h'.fieldsOf v = h.fieldsOf v := by rw [fieldsOf, payloadOf_within hw hl, fieldsOf]

/-- `takeApart` for many objects: all their fields have the owner of the
objects now. -/
theorem takeApartAll_ok : ∀ {items : List FlatVal} {h : FlatHeap} {R : List FlatVal},
    Counted lt h (items ++ R) →
      (h.takeApartAll items).2 = items.map h.fieldsOf ∧
      Counted lt (h.takeApartAll items).1 ((items.map h.fieldsOf).flatten ++ R) ∧
      Keeps lt h (h.takeApartAll items).1 ((items.map h.fieldsOf).flatten ++ R) ∧
      Within (h.takeApartAll items).1 h ∧ (h.takeApartAll items).1.nextPtr = h.nextPtr
  | [], h, _, hc => ⟨rfl, hc, fun _ _ _ => rfl, .refl h, rfl⟩
  | v :: vs, h, R, hc => by
      obtain ⟨hc₁, hw₁, hn₁⟩ := takeApart_counted (R := vs ++ R) hc
      have hk₁ := takeApart_keeps (R := vs ++ R) hc
      have hc₁' : Counted lt (h.takeApart v).1 (vs ++ (h.fieldsOf v ++ R)) :=
        hc₁.of_refs fun p => by simp only [refs_append]; omega
      obtain ⟨he, hc₂, hk₂, hw₂, hn₂⟩ := takeApartAll_ok hc₁'
      have hf : vs.map (h.takeApart v).1.fieldsOf = vs.map h.fieldsOf :=
        List.map_congr_left fun w hw => fieldsOf_within hw₁ (hc₁'.live_root (by simp [hw]))
      rw [hf] at he hc₂ hk₂
      simp only [takeApartAll, he, takeApart_snd, List.map_cons, List.flatten_cons]
      refine ⟨trivial, hc₂.of_refs fun p => by simp only [refs_append]; omega,
        Keeps.trans (h₁ := (h.takeApart v).1) (fun w hw n => ?_) (hk₂.mono fun w hw => ?_),
        hw₂.trans hw₁, hn₂.trans hn₁⟩
      · rw [List.append_assoc] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hk₁ w (List.mem_append_left _ hw) n
        · rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨_, hfs, hw⟩ := List.mem_flatten.mp hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hfs
            refine hc.keeps_within hc₁ hw₁ (vs := [w]) ?_ ?_ w List.mem_cons_self n
            · exact fun x hx => List.mem_singleton.mp hx ▸ hc.live_field hw
            · refine fun x hx => List.mem_singleton.mp hx ▸ hc₁.live_field (v := u) ?_
              rwa [fieldsOf_within hw₁ (hc₁'.live_root (by simp [hu]))]
          · exact hk₁ w (List.mem_append_right _ (List.mem_append_right _ hw)) n
      · simp only [List.mem_append] at hw ⊢
        exact hw.elim (·.elim (fun a => .inr (.inl a)) .inl) fun a => .inr (.inr a)

/-- **Building.** A new list takes the items: their fields are moved out of
objects nothing else has, and copied and counted otherwise. Flat or not, it
stands for the list of what the items stood for. -/
theorem makeList_ok {sole : Nat → Bool} {items : List FlatVal} (hc : Counted lt h (items ++ R)) :
    Counted lt (h.makeList lt sole items).1 ((h.makeList lt sole items).2 :: R) ∧
    Keeps lt h (h.makeList lt sole items).1 R ∧
    ∀ n, (h.makeList lt sole items).1.view lt (n + 1) (h.makeList lt sole items).2 =
      .list (items.map (h.view lt n)) := by
  unfold makeList
  cases hh : h.sharedHeader lt sole items with
  | none =>
      have hk := alloc_keeps (kind := .tagged) (pl := ordList lt items) hc (ordList_ok lt items)
      refine ⟨alloc_counted hc (ordList_ok lt items),
        fun v hv n => hk n v (hc.live_root (List.mem_append_right _ hv)), fun n => ?_⟩
      refine (view_ordinary (get_alloc_self h _ _) rfl n).trans ?_
      exact congrArg Data.list
        (List.map_congr_left fun v hv => hk n v (hc.live_root (List.mem_append_left _ hv)))
  | some hd =>
      have hfit := sharedHeader_some hh
      obtain ⟨he, hc₁, hk₁, -, -⟩ := takeApartAll_ok hc
      have hlen : ∀ fs ∈ items.map h.fieldsOf, fs.length = hd.arity := fun fs hfs => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hfs
        obtain ⟨-, -, -, -, -, hl, -⟩ := headerOf_some (hfit v hv)
        exact hl
      have hok : (FlatPayload.flatList hd items.length (items.map h.fieldsOf).flatten).Ok lt := by
        refine ⟨?_, by rw [flatten_length hlen, List.length_map]⟩
        cases items with
        | nil => simp [sharedHeader] at hh
        | cons v vs =>
            obtain ⟨-, -, -, -, -, -, hok⟩ := headerOf_some (hfit v List.mem_cons_self)
            exact hok
      simp only [he]
      have hk₂ := alloc_keeps (kind := .flatList) hc₁ hok
      have hk : Keeps lt h _ ((items.map h.fieldsOf).flatten ++ R) :=
        hk₁.trans fun v hv n => hk₂ n v (hc₁.live_root hv)
      refine ⟨alloc_counted hc₁ hok, hk.right, fun n => ?_⟩
      refine (view_flat (get_alloc_self _ _ _) rfl n).trans ?_
      have hch := chunks_flatten hlen
      rw [List.length_map] at hch
      rw [hch, List.map_map]
      refine congrArg Data.list (List.map_congr_left fun v hv => ?_)
      rw [Function.comp, view_fitting (hfit v hv)]
      exact itemData_keeps (hk.left.mono fun w hw =>
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hv, hw⟩) hd n

/-- **Reading.** The list keeps its item `i`, and the reader gets a value of its
own that stands for the same: for a flat list a new object whose fields are
counted once more. -/
theorem readItem_ok {p : Nat} (hc : Counted lt h R) (hp : h.Live (.ptr p)) (i : Nat) :
    Counted lt (h.readItem p i).1 ((h.readItem p i).2 :: R) ∧
    (∀ n v, h.Live v → (h.readItem p i).1.view lt n v = h.view lt n v) ∧
    ∀ n ds d, h.view lt (n + 1) (.ptr p) = .list ds → ds[i]? = some d →
      (h.readItem p i).1.view lt n (h.readItem p i).2 = d := by
  obtain ⟨s, hs⟩ := hp p rfl
  have ordinary : ∀ {pl : FlatPayload}, s.payload = pl → (∀ hd n ws, pl ≠ .flatList hd n ws) →
      let v := s.payload.children.getD i .unit
      Counted lt (h.dupVal v) (v :: R) ∧
      (∀ n v', h.Live v' → (h.dupVal v).view lt n v' = h.view lt n v') ∧
      ∀ n ds d, h.view lt (n + 1) (.ptr p) = .list ds → ds[i]? = some d →
        (h.dupVal v).view lt n v = d := by
    intro pl hpl hne v
    have hv : h.Live v := by
      cases hi : s.payload.children[i]? with
      | none => simp only [v, List.getD, hi]; exact fun _ hq => by cases hq
      | some w =>
          simp only [v, List.getD, hi]
          exact hc.live_child hs (List.mem_of_getElem? hi)
    have hk := dupVals_keeps (vs := [v]) hc (by simpa using hv)
    refine ⟨dupVal_counted hc hv, hk, fun n ds d hds hd => (hk n v hv).trans ?_⟩
    rw [view_ptr hs, hpl] at hds
    cases pl with
    | flatList hd k ws => exact absurd rfl (hne hd k ws)
    | tagged tid ord fs lay =>
        simp only [FlatPayload.data] at hds
        split at hds <;> cases hds
        rw [List.getElem?_map, Option.map_eq_some_iff] at hd
        obtain ⟨w, hw, rfl⟩ := hd
        simp [v, hpl, FlatPayload.children, hw]
    | _ => simp [FlatPayload.data] at hds
  unfold readItem
  rw [payloadOf_ptr hs]
  cases hpl : s.payload with
  | flatList hd len ws =>
      have hsub : ∀ w ∈ itemAt hd.arity ws i, w ∈ ws := fun w hw =>
        List.mem_of_mem_drop (List.mem_of_mem_take hw)
      have hl : ∀ w ∈ itemAt hd.arity ws i, h.Live w := fun w hw =>
        hc.live_child hs (by rw [hpl]; exact hsub w hw)
      obtain ⟨hok, hlen⟩ : (FlatPayload.flatList hd len ws).Ok lt := hpl ▸ hc.lists p s hs
      have hk₁ := dupVals_keeps hc hl
      obtain ⟨hc₁, hp₁⟩ := dupVals_counted hc hl
      have hch := hd.children_payload (itemAt hd.arity ws i)
      have hk₂ := alloc_keeps (kind := hd.kind) hc₁ (hd.payload_ok lt _) hch
      have hk : ∀ n v, h.Live v → _ := fun n v hv =>
        (hk₂ n v (live_of_payload hp₁ hv)).trans (hk₁ n v hv)
      refine ⟨alloc_counted hc₁ (hd.payload_ok lt _) hch, hk, fun n ds d hds hd' => ?_⟩
      rw [view_flat hs hpl] at hds
      cases hds
      have hi : i < len := by
        have := (List.getElem?_eq_some_iff.mp hd').1
        rwa [List.length_map, chunks_length] at this
      rw [List.getElem?_map, chunks_getElem? ws hi] at hd'
      cases hd'
      exact (view_item (get_alloc_self _ _ _) rfl hok n).trans
        (itemData_keeps (fun v hv n => hk n v (hl v hv)) hd n)
  | _ =>
      have := ordinary hpl (by intros; simp)
      rw [hpl] at this
      exact this

/-- **Dropping.** The last owner of a flat list frees it and drops each of its
words once; the header of the items is no pointer. -/
theorem dropVal_flatList {p len : Nat} {s : FlatSlot} {hd : ItemHeader} {ws : List FlatVal}
    (hs : h.get p = some s) (h1 : s.rc = 1) (hpl : s.payload = .flatList hd len ws) (fuel : Nat) :
    h.dropVal (fuel + 1) (.ptr p) = (h.remove p).dropVals fuel ws := by
  simp [FlatVal.ptr, dropVal, hs, h1, hpl, FlatPayload.children, dropVals]

end FlatHeap

end Flick.FlatHeap
