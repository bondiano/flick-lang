import Formal.FlatHeap.CountSteps

/-!
# What a Value of the Flat Heap Stands For (`Formal.FlatHeap.Data`)

`h.view lt n v` is the immutable data `v` stands for in the heap `h`, down to
`n` objects deep: records, tagged values and lists by their fields, all other
objects by their address and what they hold. A flat list stands for the list of
items an ordinary list has an object each for. Two heaps in which a value has
the same view at every depth cannot be told apart through that value, except by
the addresses and counts of the objects that make up the data.

`Counted.same_view` says that a step that changes no object that stays, such
as a new object, a drop or a count, changes the view of no value that both
heaps have. The steps of `Formal.FlatHeap.CountSteps` get this from it.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- Immutable data: `cut` is where the depth of a view ends. -/
inductive Data where
  | cut
  | scalar (v : FlatVal)
  | other (p : Nat) (payload : Option FlatPayload)
  | tagged (tagId ordCount : Nat) (fields : List Data)
  | record (shapeId : Nat) (fields : List Data)
  | list (items : List Data)

/-- The data an item with this header is. -/
def ItemHeader.data : ItemHeader → List Data → Data
  | .tagged tid ord _, ds => .tagged tid ord ds
  | .record sid _, ds => .record sid ds

/-- The data an object at `p` is, when `field` is that of its fields. An item of
a flat list counts as an object of its own, so its fields are one deeper:
`inner` is the data of those, unless the depth ends before. -/
def FlatPayload.data (lt p : Nat) (field : FlatVal → Data) (inner : Option (FlatVal → Data)) :
    FlatPayload → Data
  | .tagged tid ord fs _ =>
      if tid = lt then .list (fs.map field) else .tagged tid ord (fs.map field)
  | .record sid fs => .record sid (fs.map field)
  | .flatList hd n ws => .list ((chunks hd.arity n ws).map fun item =>
      match inner with
      | none => .cut
      | some f => hd.data (item.map f))
  | pl => .other p (some pl)

theorem FlatPayload.data_congr {lt p : Nat} {f f' : FlatVal → Data}
    {g g' : Option (FlatVal → Data)} {pl : FlatPayload}
    (hf : ∀ v ∈ pl.children, f v = f' v)
    (hg : ∀ v ∈ pl.children, g.map (· v) = g'.map (· v)) (hnone : g = none ↔ g' = none) :
    pl.data lt p f g = pl.data lt p f' g' := by
  cases pl <;> simp only [FlatPayload.data, FlatPayload.children] at *
  · rw [List.map_congr_left hf]
  · rw [List.map_congr_left hf]
  · congr 1
    refine List.map_congr_left fun it hit => ?_
    cases g <;> cases g' <;> simp at hnone hg ⊢
    rw [List.map_congr_left fun v hv => hg v (mem_of_mem_chunks hit v hv)]

/-- An item with an object of its own is the same data as in a flat list. -/
theorem ItemHeader.data_payload {lt p : Nat} {hd : ItemHeader} (hok : hd.Ok lt)
    (fs : List FlatVal) (f : FlatVal → Data) (g : Option (FlatVal → Data)) :
    (hd.payload fs).data lt p f g = hd.data (fs.map f) := by
  cases hd with
  | tagged tid ord k =>
      have : tid ≠ lt := fun h => hok.2.2 ord k (by rw [h])
      simp [ItemHeader.payload, FlatPayload.data, ItemHeader.data, this]
  | record sid k => rfl

theorem ItemHeader.children_payload (hd : ItemHeader) (fs : List FlatVal) :
    (hd.payload fs).children = fs := by cases hd <;> rfl

theorem ItemHeader.payload_ok (lt : Nat) (hd : ItemHeader) (fs : List FlatVal) :
    (hd.payload fs).Ok lt := by cases hd <;> trivial

namespace FlatHeap

/-- The data `v` stands for in `h`, down to `n` objects deep. -/
def view (lt : Nat) (h : FlatHeap) : Nat → FlatVal → Data
  | 0, _ => .cut
  | n + 1, v =>
      match v.ptr? with
      | none => .scalar v
      | some p =>
          match h.payloadOf v with
          | none => .other p none
          | some pl => pl.data lt p (h.view lt n)
              (match n with
              | 0 => none
              | m + 1 => some (h.view lt m))

/-- The view of the fields of an item in a flat list that is viewed `n` deep. -/
def inner (lt : Nat) (h : FlatHeap) : Nat → Option (FlatVal → Data)
  | 0 => none
  | m + 1 => some (h.view lt m)

private theorem view_succ (lt : Nat) (h : FlatHeap) (n : Nat) (v : FlatVal) :
    h.view lt (n + 1) v =
      match v.ptr? with
      | none => .scalar v
      | some p =>
          match h.payloadOf v with
          | none => .other p none
          | some pl => pl.data lt p (h.view lt n) (h.inner lt n) := by
  rw [view.eq_def]
  cases n <;> rfl

theorem view_ptr {lt : Nat} {h : FlatHeap} {p : Nat} {s : FlatSlot} (hp : h.get p = some s)
    (n : Nat) : h.view lt (n + 1) (.ptr p) = s.payload.data lt p (h.view lt n) (h.inner lt n) := by
  rw [view_succ, payloadOf_ptr hp]
  rfl

theorem view_scalar {lt : Nat} {h : FlatHeap} {v : FlatVal} (hv : v.ptr? = none) (n : Nat) :
    h.view lt (n + 1) v = .scalar v := by
  rw [view_succ, hv]

/-- `vs` stand for the same data in both heaps. -/
def Keeps (lt : Nat) (h h' : FlatHeap) (vs : List FlatVal) : Prop :=
  ∀ v ∈ vs, ∀ n, h'.view lt n v = h.view lt n v

namespace Keeps

variable {lt : Nat} {h h₁ h₂ : FlatHeap} {vs ws : List FlatVal}

theorem trans (a : Keeps lt h h₁ vs) (b : Keeps lt h₁ h₂ vs) : Keeps lt h h₂ vs :=
  fun v hv n => (b v hv n).trans (a v hv n)

theorem mono (a : Keeps lt h h₁ vs) (hs : ∀ v ∈ ws, v ∈ vs) : Keeps lt h h₁ ws :=
  fun v hv => a v (hs v hv)

theorem left (a : Keeps lt h h₁ (vs ++ ws)) : Keeps lt h h₁ vs :=
  a.mono fun _ => List.mem_append_left _

theorem right (a : Keeps lt h h₁ (vs ++ ws)) : Keeps lt h h₁ ws :=
  a.mono fun _ => List.mem_append_right _

theorem map (a : Keeps lt h h₁ vs) (n : Nat) : vs.map (h₁.view lt n) = vs.map (h.view lt n) :=
  List.map_congr_left fun v hv => a v hv n

end Keeps

/-- When the objects that two counted heaps both have hold the same, a value
that both have stands for the same data in both. -/
theorem Counted.same_view {lt : Nat} {h h' : FlatHeap} {R R' : List FlatVal}
    (hc : Counted lt h R) (hc' : Counted lt h' R')
    (hs : ∀ p s s', h.get p = some s → h'.get p = some s' → s'.payload = s.payload) :
    ∀ (n : Nat) (v : FlatVal), h.Live v → h'.Live v → h'.view lt n v = h.view lt n v
  | 0, _, _, _ => rfl
  | n + 1, v, hv, hv' => by
      cases hvp : v.ptr? with
      | none => rw [view_scalar hvp, view_scalar hvp]
      | some p =>
          obtain ⟨s, hp⟩ := hv p hvp
          obtain ⟨s', hp'⟩ := hv' p hvp
          have he := hs p s s' hp hp'
          rw [ptr_of_ptr? hvp, view_ptr hp, view_ptr hp', he]
          have live : ∀ c ∈ s.payload.children, h.Live c ∧ h'.Live c := fun c hcm =>
            ⟨hc.live_child hp hcm, hc'.live_child hp' (he ▸ hcm)⟩
          refine FlatPayload.data_congr
            (fun c hcm => hc.same_view hc' hs n c (live c hcm).1 (live c hcm).2) ?_ ?_
          · intro c hcm
            cases n with
            | zero => rfl
            | succ m =>
                simp [inner, hc.same_view hc' hs m c (live c hcm).1 (live c hcm).2]
          · cases n <;> simp [inner]

/-! ## The steps keep what stays -/

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

theorem Counted.keeps_within {h' : FlatHeap} {R' vs : List FlatVal} (hc : Counted lt h R)
    (hc' : Counted lt h' R') (hw : Within h' h) (hl : ∀ v ∈ vs, h.Live v)
    (hl' : ∀ v ∈ vs, h'.Live v) : Keeps lt h h' vs := fun v hv n =>
  hc.same_view hc' (fun p s s' hs hs' => by
    obtain ⟨t, ht, e⟩ := hw p s' hs'
    rw [hs] at ht
    cases ht
    exact e) n v (hl v hv) (hl' v hv)

/-- Dropping values changes nothing for the owners of others. -/
theorem release_keeps {vs : List FlatVal} (hc : Counted lt h (vs ++ R)) :
    Keeps lt h (h.release vs) R :=
  have ⟨hc', hw, _⟩ := release_counted hc
  hc.keeps_within hc' hw (fun _ hv => hc.live_root (List.mem_append_right _ hv))
    fun _ hv => hc'.live_root hv

/-- Taking an object apart changes nothing for its other owners, nor what its
fields stand for. -/
theorem takeApart_keeps {v : FlatVal} (hc : Counted lt h (v :: R)) :
    Keeps lt h (h.takeApart v).1 (h.fieldsOf v ++ R) := by
  obtain ⟨hc', hw, -⟩ := takeApart_counted hc
  refine hc.keeps_within hc' hw (fun w hw => ?_) fun _ hv => hc'.live_root hv
  rcases List.mem_append.mp hw with hw | hw
  · cases hvp : v.ptr? with
    | none => simp [fieldsOf, payloadOf, hvp] at hw
    | some p =>
        obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p hvp
        rw [ptr_of_ptr? hvp, fieldsOf_ptr hs] at hw
        exact hc.live_child hs hw
  · exact hc.live_root (List.mem_cons_of_mem _ hw)

theorem dupVals_keeps {vs : List FlatVal} (hc : Counted lt h R) (hl : ∀ v ∈ vs, h.Live v) :
    ∀ n v, h.Live v → (h.dupVals vs).view lt n v = h.view lt n v := fun n v hv =>
  have ⟨hc', hp⟩ := dupVals_counted hc hl
  hc.same_view hc' (fun p s s' hs hs' => by
    have := hp p
    rw [hs, hs'] at this
    simpa using this) n v hv (live_of_payload hp hv)

/-- A new object at a free address changes nothing for what was there. -/
theorem place_keeps {p : Nat} {s : FlatSlot} {cs : List FlatVal} (hc : Counted lt h (cs ++ R))
    (hfree : h.get p = none) (hp : p < h.nextPtr) (hrc : s.rc = 1) (hok : s.payload.Ok lt)
    (hcs : s.payload.children = cs := by rfl) :
    ∀ n v, h.Live v → (h.place p s).view lt n v = h.view lt n v := fun n v hv =>
  have old : ∀ {q t}, h.get q = some t → (h.place p s).get q = some t := fun {q t} hq => by
    rw [get_place_ne h s fun e => by rw [e, hfree] at hq; cases hq]
    exact hq
  hc.same_view (place_counted hc hfree hp hrc hok hcs)
    (fun q t t' ht ht' => by rw [old ht] at ht'; cases ht'; rfl) n v hv
    fun q hq => have ⟨t, ht⟩ := hv q hq; ⟨t, old ht⟩

theorem alloc_keeps {kind : ObjKind} {pl : FlatPayload} {cs : List FlatVal}
    (hc : Counted lt h (cs ++ R)) (hok : pl.Ok lt) (hcs : pl.children = cs := by rfl) :
    ∀ n v, h.Live v → (h.alloc kind pl).1.view lt n v = h.view lt n v :=
  fun n v hv =>
  have old : ∀ {q t}, h.get q = some t → (h.alloc kind pl).1.get q = some t := fun hq => by
    rw [get_alloc_ne h kind pl (Nat.ne_of_lt (hc.lt_next hq))]
    exact hq
  hc.same_view (alloc_counted hc hok hcs)
    (fun q t t' ht ht' => by rw [old ht] at ht'; cases ht'; rfl) n v hv
    fun q hq => have ⟨t, ht⟩ := hv q hq; ⟨t, old ht⟩

/-- The data of an object whose fields stand for the same in `h`. -/
theorem view_new {h' : FlatHeap} {p : Nat} {s : FlatSlot} (hp : h'.get p = some s)
    (hk : Keeps lt h h' s.payload.children) (n : Nat) :
    h'.view lt (n + 1) (.ptr p) = s.payload.data lt p (h.view lt n) (h.inner lt n) := by
  rw [view_ptr hp]
  refine FlatPayload.data_congr (fun v hv => hk v hv n) (fun v hv => ?_) ?_
  · cases n with
    | zero => rfl
    | succ m => simp [inner, hk v hv m]
  · cases n <;> simp [inner]

/-! ## The data of lists -/

/-- The data of an item with the fields `fs`, viewed `n` deep. -/
def itemData (lt : Nat) (h : FlatHeap) (hd : ItemHeader) (n : Nat) (fs : List FlatVal) : Data :=
  match h.inner lt n with
  | none => .cut
  | some f => hd.data (fs.map f)

theorem itemData_keeps {h' : FlatHeap} {fs : List FlatVal} (hk : Keeps lt h h' fs)
    (hd : ItemHeader) (n : Nat) : h'.itemData lt hd n fs = h.itemData lt hd n fs := by
  cases n with
  | zero => rfl
  | succ n => simp only [itemData, inner, hk.map n]

/-- An object with the header and fields of an item is the same data. -/
theorem view_item {p : Nat} {s : FlatSlot} {hd : ItemHeader} {fs : List FlatVal}
    (hp : h.get p = some s) (hs : s.payload = hd.payload fs) (hok : hd.Ok lt) (n : Nat) :
    h.view lt n (.ptr p) = h.itemData lt hd n fs := by
  cases n with
  | zero => rfl
  | succ n => rw [view_ptr hp, hs, ItemHeader.data_payload hok]; rfl

theorem view_flat {p len : Nat} {s : FlatSlot} {hd : ItemHeader} {ws : List FlatVal}
    (hp : h.get p = some s) (hs : s.payload = .flatList hd len ws) (n : Nat) :
    h.view lt (n + 1) (.ptr p) = .list ((chunks hd.arity len ws).map (h.itemData lt hd n)) := by
  rw [view_ptr hp, hs]; rfl

theorem view_ordinary {p ord : Nat} {s : FlatSlot} {items : List FlatVal}
    {lay : Option CellLayout} (hp : h.get p = some s) (hs : s.payload = .tagged lt ord items lay)
    (n : Nat) : h.view lt (n + 1) (.ptr p) = .list (items.map (h.view lt n)) := by
  rw [view_ptr hp, hs]; simp [FlatPayload.data]

/-- The object at `p` is a list, flat or ordinary. -/
def IsList (lt : Nat) (h : FlatHeap) (p : Nat) : Prop :=
  ∃ s, h.get p = some s ∧ ((∃ hd n ws, s.payload = .flatList hd n ws) ∨
    ∃ ord items lay, s.payload = .tagged lt ord items lay)

/-- A list stands for as many items as its length says, at every depth. -/
theorem view_list {p : Nat} (hp : h.IsList lt p) (n : Nat) :
    ∃ ds, h.view lt (n + 1) (.ptr p) = .list ds ∧ ds.length = h.lenOf (.ptr p) := by
  obtain ⟨s, hs, ⟨hd, len, ws, he⟩ | ⟨ord, items, lay, he⟩⟩ := hp
  · exact ⟨_, view_flat hs he n, by simp [lenOf, payloadOf_ptr hs, he, FlatPayload.len, chunks_length]⟩
  · exact ⟨_, view_ordinary hs he n, by
      simp [lenOf, payloadOf_ptr hs, he, FlatPayload.len, FlatPayload.children]⟩

/-- What stands for a list is one. -/
theorem isList_of_view {p n : Nat} {ds : List Data} (hd : h.view lt (n + 1) (.ptr p) = .list ds)
    (hl : h.Live (.ptr p)) : h.IsList lt p := by
  obtain ⟨s, hs⟩ := hl p rfl
  rw [view_ptr hs] at hd
  refine ⟨s, hs, ?_⟩
  cases hpl : s.payload with
  | flatList hd k ws => exact .inl ⟨hd, k, ws, rfl⟩
  | tagged tid ord fs lay =>
      rw [hpl] at hd
      simp only [FlatPayload.data] at hd
      split at hd <;> cases hd
      rename_i htid
      exact .inr ⟨ord, fs, lay, by rw [htid]⟩
  | _ => rw [hpl] at hd; simp [FlatPayload.data] at hd

end FlatHeap

end Flick.FlatHeap
