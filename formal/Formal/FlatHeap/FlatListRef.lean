import Formal.FlatHeap.FlatListAppend
import Formal.FlatHeap.FlatListLend

/-!
# Flat Lists and the Lists of the Reference (`Formal.FlatHeap.FlatListRef`)

The Reference keeps ordinary lists, with an object for each item. A flat list
has no such objects, and reading an item twice gives two, so no bijection of
objects with equal counts (`FlatSim`) can relate the two. `Means` relates a
Reference value to a flat one by the data both stand for: lists item by item,
records and tagged values field by field, everything else as `ValSim` does.

Values that `FlatSim` relates are related so (`means_of_flatSim`), and so are
the results of all operations on flat lists and of their Reference
counterparts.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- The names the two heaps give to tags, shapes and objects. -/
structure Names where
  listTag : Nat
  tagOfId : Nat → Nat
  shapeFields : Nat → Option (List Nat)
  ρ : PtrMap

/-- An object that is no plain data: a boxed integer by its number, all others by
`ρ`, whose objects `FlatSim` relates by what they hold. -/
def OtherSim (ρ : PtrMap) : Val → Nat → Option FlatPayload → Prop
  | .int i, _, some (.i64 j) => i = j
  | .obj id, p, some _ => ρ p = some id
  | _, _, _ => False

/-- `d` is the data the Reference value `v` stands for in `href`, down to `n`
objects deep. -/
def RefSim (N : Names) (href : Heap) : Nat → Val → Data → Prop
  | 0, _, _ => True
  | _ + 1, _, .cut => False
  | _ + 1, v, .scalar fv =>
      fv.ptr? = none ∧ ValSim (fun _ => none) N.tagOfId N.shapeFields .empty v fv
  | _ + 1, v, .other p pl => OtherSim N.ρ v p pl
  | n + 1, v, .tagged tid ord ds => ∃ id rc fs lay, v = .obj id ∧
      href.get id = some ⟨rc, .tagged (N.tagOfId tid) ord fs lay⟩ ∧ All₂ (RefSim N href n) fs ds
  | n + 1, v, .record sid ds => ∃ id rc rfs fids, v = .obj id ∧
      href.get id = some ⟨rc, .record rfs⟩ ∧ N.shapeFields sid = some fids ∧
      rfs.length = ds.length ∧
      All₂ (fun e d => e.1 = d.1 ∧ RefSim N href n e.2 d.2) rfs (fids.zip ds)
  | n + 1, v, .list ds => ∃ id rc ord fs lay, v = .obj id ∧
      href.get id = some ⟨rc, .tagged (N.tagOfId N.listTag) ord fs lay⟩ ∧
      All₂ (RefSim N href n) fs ds

/-- `fv` stands in `h` for the same data as the Reference value `v` in `href`. -/
def Means (N : Names) (href : Heap) (h : FlatHeap) (v : Val) (fv : FlatVal) : Prop :=
  ∀ n, RefSim N href n v (h.view N.listTag n fv)

/-- `id` is a list of the values `vs` in the Reference heap. -/
def RefList (N : Names) (href : Heap) (id : ObjId) (vs : List Val) : Prop :=
  ∃ rc ord lay, href.get id = some ⟨rc, .tagged (N.tagOfId N.listTag) ord vs lay⟩

/-- `href'` has all objects of `href`, with any counts. -/
def Extends (href href' : Heap) : Prop :=
  ∀ id rc obj, href.get id = some ⟨rc, obj⟩ → ∃ rc', href'.get id = some ⟨rc', obj⟩

/-- `v` is no pointer to an object the Reference heap lacks. -/
def RefLive (href : Heap) (v : Val) : Prop := ∀ id, v = .obj id → ∃ e, href.get id = some e

variable {N : Names} {href href' : Heap} {h h' : FlatHeap} {R : List FlatVal}

private theorem All₂.map_right {α β γ : Type} {r : α → γ → Prop} {f : β → γ} :
    ∀ {xs : List α} {ys : List β}, All₂ (fun a b => r a (f b)) xs ys → All₂ r xs (ys.map f)
  | _, _, .nil => .nil
  | _, _, .cons a b => .cons a (All₂.map_right b)

private theorem All₂.append {α β : Type} {r : α → β → Prop} {us : List α} {ws : List β}
    (h' : All₂ r us ws) : ∀ {xs : List α} {ys : List β}, All₂ r xs ys →
      All₂ r (xs ++ us) (ys ++ ws)
  | _, _, .nil => h'
  | _, _, .cons a b => .cons a (All₂.append h' b)

private theorem All₂.set {α β : Type} {r : α → β → Prop} {a : α} {b : β} (hab : r a b) :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → ∀ i, All₂ r (xs.set i a) (ys.set i b)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ hs, 0 => .cons hab hs
  | _, _, .cons h hs, i + 1 => .cons h (All₂.set hab hs i)

private theorem All₂.imp_mem {α β : Type} {r s : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ a ∈ xs, ∀ b, r a b → s a b) → All₂ r xs ys → All₂ s xs ys
  | _, _, _, .nil => .nil
  | _, _, hi, .cons h hs => .cons (hi _ List.mem_cons_self _ h)
      (All₂.imp_mem (fun a ha => hi a (List.mem_cons_of_mem _ ha)) hs)

/-- More objects in the Reference heap, and other counts, change no data. -/
theorem RefSim.mono (hx : Extends href href') :
    ∀ {n v d}, RefSim N href n v d → RefSim N href' n v d := by
  intro n
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
      intro v d hd
      cases d with
      | tagged tid ord ds =>
          obtain ⟨id, rc, fs, lay, rfl, hg, ha⟩ := hd
          obtain ⟨rc', hg'⟩ := hx _ _ _ hg
          exact ⟨id, rc', fs, lay, rfl, hg', ha.imp ih⟩
      | record sid ds =>
          obtain ⟨id, rc, rfs, fids, rfl, hg, hs, hl, ha⟩ := hd
          obtain ⟨rc', hg'⟩ := hx _ _ _ hg
          exact ⟨id, rc', rfs, fids, rfl, hg', hs, hl, ha.imp fun ⟨a, b⟩ => ⟨a, ih b⟩⟩
      | list ds =>
          obtain ⟨id, rc, ord, fs, lay, rfl, hg, ha⟩ := hd
          obtain ⟨rc', hg'⟩ := hx _ _ _ hg
          exact ⟨id, rc', ord, fs, lay, rfl, hg', ha.imp ih⟩
      | _ => exact hd

/-- What an operation keeps for the owner of a value, it keeps in terms of the
Reference as well. -/
theorem Means.keeps {vs : List FlatVal} (hk : FlatHeap.Keeps N.listTag h h' vs) {v : Val}
    {fv : FlatVal} (hv : fv ∈ vs) (hm : Means N href h v fv) : Means N href h' v fv := fun n => by
  rw [hk fv hv n]; exact hm n

/-- In heaps that `FlatSim` relates, related values stand for the same data. -/
theorem means_of_flatSim {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ : PtrMap} (hsim : FlatSim tagOfId shapeFields ρ href h)
    (hclosed : ∀ id e, href.get id = some e → ∀ c ∈ e.obj.children, RefLive href c) (lt : Nat)
    {v : Val} {fv : FlatVal} (hv : ValSim ρ tagOfId shapeFields h v fv) (hl : RefLive href v) :
    Means ⟨lt, tagOfId, shapeFields, ρ⟩ href h v fv := by
  intro n
  induction n generalizing v fv with
  | zero => trivial
  | succ n ih =>
      have fields : ∀ {fs : List Val} {ffs : List FlatVal}, (∀ c ∈ fs, RefLive href c) →
          All₂ (ValSim ρ tagOfId shapeFields h) fs ffs →
          All₂ (RefSim ⟨lt, tagOfId, shapeFields, ρ⟩ href n) fs (ffs.map (h.view lt n)) :=
        fun hc ha => All₂.map_right (All₂.imp_mem (fun c hcm _ hs => ih hs (hc c hcm)) ha)
      cases hv with
      | unit => rw [FlatHeap.view_scalar rfl]; exact ⟨rfl, .unit⟩
      | bool b => rw [FlatHeap.view_scalar rfl]; exact ⟨rfl, .bool b⟩
      | intSmall i hi => rw [FlatHeap.view_scalar rfl]; exact ⟨rfl, .intSmall i hi⟩
      | reuseNull => rw [FlatHeap.view_scalar rfl]; exact ⟨rfl, .reuseNull⟩
      | owner oid => rw [FlatHeap.view_scalar rfl]; exact ⟨rfl, .owner oid⟩
      | intBoxed i p rc hp => rw [FlatHeap.view_ptr hp]; exact rfl
      | @obj id p hp =>
          obtain ⟨⟨rc, obj⟩, he⟩ := hl id rfl
          obtain ⟨p', s, hp', hs, -, hslot⟩ := hsim.correspond he
          obtain rfl := hsim.mapInj hp' hp
          have hcl := hclosed id _ he
          rw [FlatHeap.view_ptr hs]
          cases hpl : s.payload with
          | tagged tid ord ffs lay =>
              cases obj <;> simp only [SlotSim, hpl] at hslot
              obtain ⟨-, rfl, rfl, rfl, hfs⟩ := hslot
              simp only [FlatPayload.data]
              split
              · rename_i htid
                subst htid
                exact ⟨id, rc, _, _, _, rfl, he, fields hcl hfs⟩
              · exact ⟨id, rc, _, _, rfl, he, fields hcl hfs⟩
          | record sid ffs =>
              cases obj <;> simp only [SlotSim, hpl] at hslot
              obtain ⟨-, fids, hsh, hlen, hfs⟩ := hslot
              refine ⟨id, rc, _, fids, rfl, he, hsh, by simpa using hlen, ?_⟩
              rw [List.zip_map_right]
              refine All₂.map_right (All₂.imp_mem (fun e hem d hd => ⟨hd.1, ih hd.2 ?_⟩) hfs)
              exact hcl _ (List.mem_map_of_mem hem)
          | flatList hd k ws => cases obj <;> simp only [SlotSim, hpl] at hslot
          | _ => exact hp

/-- A value is a list of the Reference exactly when its data is a list of the
data of the items. -/
theorem means_list {id : ObjId} {vs : List Val} (hr : RefList N href id vs) {fv : FlatVal}
    (hd : ∀ n, ∃ ds, h.view N.listTag (n + 1) fv = .list ds ∧ All₂ (RefSim N href n) vs ds) :
    Means N href h (.obj id) fv
  | 0 => trivial
  | n + 1 => by
      obtain ⟨ds, he, ha⟩ := hd n
      obtain ⟨rc, ord, lay, hg⟩ := hr
      rw [he]
      exact ⟨id, rc, ord, vs, lay, rfl, hg, ha⟩

theorem Means.items {id : ObjId} {vs : List Val} (hr : RefList N href id vs) {p : Nat}
    (hm : Means N href h (.obj id) (.ptr p)) (hp : h.IsList N.listTag p) (n : Nat) :
    ∃ ds, h.view N.listTag (n + 1) (.ptr p) = .list ds ∧ All₂ (RefSim N href n) vs ds := by
  obtain ⟨ds, hds, -⟩ := FlatHeap.view_list hp n
  have := hm (n + 1)
  rw [hds] at this
  obtain ⟨id', rc, ord, fs, lay, hid, hg, ha⟩ := this
  obtain ⟨rc', ord', lay', hg'⟩ := hr
  cases hid
  rw [hg] at hg'
  cases hg'
  exact ⟨ds, hds, ha⟩

/-- A list built from items, flat or not, is the list the Reference makes of
the values the items stand for. -/
theorem makeList_means {sole : Nat → Bool} {items : List FlatVal} {vs : List Val} {id : ObjId}
    (hc : FlatHeap.Counted N.listTag h (items ++ R)) (hm : All₂ (Means N href h) vs items)
    (hx : Extends href href') (hr : RefList N href' id vs) :
    Means N href' (h.makeList N.listTag sole items).1 (.obj id)
      (h.makeList N.listTag sole items).2 :=
  means_list hr fun n => ⟨_, (FlatHeap.makeList_ok hc).2.2 n,
    All₂.map_right (hm.imp fun a => RefSim.mono hx (a n))⟩

/-- Item `i` of a list is item `i` of the Reference list. -/
theorem readItem_means {id : ObjId} {vs : List Val} {v : Val} {p i : Nat}
    (hc : FlatHeap.Counted N.listTag h R) (hp : h.IsList N.listTag p)
    (hr : RefList N href id vs) (hm : Means N href h (.obj id) (.ptr p)) (hv : vs[i]? = some v) :
    Means N href (h.readItem p i).1 v (h.readItem p i).2 := fun n => by
  obtain ⟨ds, hds, ha⟩ := hm.items hr hp n
  obtain ⟨d, hd, hvd⟩ := ha.getElem? i hv
  have hl : h.Live (.ptr p) := fun q hq => by cases hq; exact ⟨_, hp.choose_spec.1⟩
  rw [(FlatHeap.readItem_ok hc hl i).2.2 n ds d hds hd]
  exact hvd

/-- So is the item an iterator gets. -/
theorem lendItem_means {id : ObjId} {vs : List Val} {v : Val} {p i : Nat} {spare : FlatVal}
    (hc : FlatHeap.Counted N.listTag h (spare :: R)) (hin : .ptr p ∈ R)
    (hp : h.IsList N.listTag p) (hr : RefList N href id vs)
    (hm : Means N href h (.obj id) (.ptr p)) (hv : vs[i]? = some v) :
    Means N href (h.lendItem N.listTag p i spare).1 v (h.lendItem N.listTag p i spare).2.1 :=
  fun n => by
  obtain ⟨ds, hds, ha⟩ := hm.items hr hp n
  obtain ⟨d, hd, hvd⟩ := ha.getElem? i hv
  rw [(FlatHeap.lendItem_ok hc hin i).2.2 n ds d hds hd]
  exact hvd

/-- So is the item that the only owner of a list takes out. -/
theorem takeItem_means {id : ObjId} {vs : List Val} {v : Val} {p len i : Nat} {spare : FlatVal}
    (hc : FlatHeap.Counted N.listTag h (.ptr p :: spare :: R)) (ho : h.OwnList p len)
    (hi : i < len) (hb : h.Blank spare) (hp : h.IsList N.listTag p) (hr : RefList N href id vs)
    (hm : Means N href h (.obj id) (.ptr p)) (hv : vs[i]? = some v) :
    Means N href (h.takeItem N.listTag p i spare).1 v (h.takeItem N.listTag p i spare).2.1 :=
  fun n => by
  obtain ⟨ds, hds, ha⟩ := hm.items hr hp n
  obtain ⟨d, hd, hvd⟩ := ha.getElem? i hv
  rw [((FlatHeap.takeItem_ok hc ho hi hb).2.2.2.2 n ds hds).2 d hd]
  exact hvd

/-- A list with another item `i` is the Reference list with that item. -/
theorem putItem_means {id id' : ObjId} {vs : List Val} {v : Val} {p len i : Nat}
    {item spare : FlatVal} (hc : FlatHeap.Counted N.listTag h (.ptr p :: item :: spare :: R))
    (ho : h.OwnList p len) (hi : i < len) (hb : h.Blank spare) (hp : h.IsList N.listTag p)
    (hr : RefList N href id vs) (hm : Means N href h (.obj id) (.ptr p))
    (hv : Means N href h v item) (hx : Extends href href')
    (hr' : RefList N href' id' (vs.set i v)) :
    Means N href' (h.putItem N.listTag p i item spare).1 (.obj id') (.ptr p) :=
  means_list hr' fun n =>
    have ⟨ds, hds, ha⟩ := hm.items hr hp n
    ⟨_, (FlatHeap.putItem_ok hc ho hi hb).2.2.2.2 n ds hds,
      (All₂.set (hv n) ha i).imp (RefSim.mono hx)⟩

/-- One step of a map in place: item `i` is taken out of the list, the code in
between makes the heap `h'` and a new item of it and leaves the list alone, and
the new item is put in. The list is the Reference list with that item then. It
is still a list, and by `putItem_ok` it has its one owner and its length, so the
next step can follow. -/
theorem mapItem_means {id id' : ObjId} {vs : List Val} {v : Val} {p len i : Nat}
    {item spare : FlatVal} {R' : List FlatVal}
    (hc : FlatHeap.Counted N.listTag h (.ptr p :: spare :: R)) (ho : h.OwnList p len)
    (hi : i < len) (hb : h.Blank spare) (hp : h.IsList N.listTag p) (hr : RefList N href id vs)
    (hm : Means N href h (.obj id) (.ptr p)) (hx : Extends href href')
    (hk : FlatHeap.Keeps N.listTag (h.takeItem N.listTag p i spare).1 h' [.ptr p])
    (hc' : FlatHeap.Counted N.listTag h'
      (.ptr p :: item :: (h.takeItem N.listTag p i spare).2.2 :: R'))
    (ho' : h'.OwnList p len) (hb' : h'.Blank (h.takeItem N.listTag p i spare).2.2)
    (hv : Means N href' h' v item) (hr' : RefList N href' id' (vs.set i v)) :
    let h'' := (h'.putItem N.listTag p i item (h.takeItem N.listTag p i spare).2.2).1
    Means N href' h'' (.obj id') (.ptr p) ∧ h''.IsList N.listTag p := by
  intro h''
  have hput := FlatHeap.putItem_ok hc' ho' hi hb'
  have view : ∀ n, ∃ ds, h''.view N.listTag (n + 1) (.ptr p) = .list ds ∧
      All₂ (RefSim N href' n) (vs.set i v) ds := fun n => by
    obtain ⟨ds, hds, ha⟩ := hm.items hr hp n
    obtain ⟨hole, hole'⟩ := ((FlatHeap.takeItem_ok hc ho hi hb).2.2.2.2 n ds hds).1
    refine ⟨_, hput.2.2.2.2 n (ds.set i hole) ((hk _ List.mem_cons_self _).trans hole'), ?_⟩
    rw [List.set_set]
    exact All₂.set (hv n) (ha.imp (RefSim.mono hx)) i
  obtain ⟨ds, hds, -⟩ := view 0
  exact ⟨means_list hr' view,
    FlatHeap.isList_of_view hds (hput.1.live_root List.mem_cons_self)⟩

/-- The items of two lists after each other are the Reference list of both. -/
theorem append_means {id₁ id₂ id' : ObjId} {vs us : List Val} {p r : Nat}
    (hc : FlatHeap.Counted N.listTag h (.ptr p :: .ptr r :: R))
    (hp : h.IsList N.listTag p) (hr : h.IsList N.listTag r)
    (h₁ : RefList N href id₁ vs) (hm₁ : Means N href h (.obj id₁) (.ptr p))
    (h₂ : RefList N href id₂ us) (hm₂ : Means N href h (.obj id₂) (.ptr r))
    (hx : Extends href href') (hr' : RefList N href' id' (vs ++ us)) :
    Means N href' (h.append N.listTag p r).1 (.obj id') (h.append N.listTag p r).2 :=
  means_list hr' fun n =>
    have ⟨ds, hds, ha⟩ := hm₁.items h₁ hp n
    have ⟨es, hes, hb⟩ := hm₂.items h₂ hr n
    ⟨_, (FlatHeap.append_ok hc hp hr).2.2 n ds es hds hes,
      (All₂.append hb ha).imp (RefSim.mono hx)⟩

/-- Turning a list into an ordinary one changes nothing in terms of the
Reference, for any value of the heap. -/
theorem boxItems_means {v : Val} {fv : FlatVal} (hc : FlatHeap.Counted N.listTag h R)
    (hl : h.Live fv) (hm : Means N href h v fv) (p : Nat) :
    Means N href (h.boxItems N.listTag p) v fv := fun n => by
  rw [(FlatHeap.boxItems_ok hc p).2.1 n fv hl]; exact hm n

/-- The operations one after another on lists of records that share a boxed
integer, with 9 as the list tag: whether the list was flat to the end, its
length then, and how many objects are left when all owners drop what they have. -/
private def flatListCheck (last : FlatPayload) : Bool × Nat × Nat :=
  let (h, n) := FlatHeap.empty.alloc .i64 (.i64 5)
  let (h, a) := h.alloc .record (.record 3 [n, .bool true])
  let (h, b) := (h.dupVal n).alloc .record (.record 3 [n, .bool false])
  let (h, l) := (h.dupVal b).makeList 9 (fun _ => false) [a, b]
  let p := l.ptr?.getD 0
  let (h, x, spare) := h.lendItem 9 p 1 .unit
  let (h, y, spare') := h.takeItem 9 p 0 .unit
  let (h, spare') := h.putItem 9 p 0 y spare'
  let (h, c) := h.alloc .record (.record 3 [.unit, .unit])
  let (h, r) := h.makeList 9 (fun _ => false) [c]
  let (h, l) := h.append 9 p (r.ptr?.getD 0)
  let (h, z) := h.alloc .tagged last
  let (h, spare'') := h.putItem 9 p 2 z .unit
  (match h.payloadOf l with | some (.flatList ..) => true | _ => false, h.lenOf l,
    (h.release [b, x, spare, spare', spare'', l]).slots.length)

example : flatListCheck (.record 3 [.unit, .unit]) = (true, 3, 0) := rfl
example : flatListCheck (.tagged 1 0 [] none) = (false, 3, 0) := rfl

end Flick.FlatHeap
