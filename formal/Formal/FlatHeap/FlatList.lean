import Formal.FlatHeap.Layout
import Formal.FlatHeap.ItemWords

/-!
# Flat Lists on the Flat Heap (`Formal.FlatHeap.FlatList`)

The operations of `vm/core/src/flat/{flat_items,flat_item_edits,list_append}.rs`
on lists that keep the fields of their items side by side
(`FlatPayload.flatList`), and that none of them allocates a string.

An ordinary list is a tagged object with the list tag `lt` whose fields are the
items, as everywhere in this model. Blocks have no sizes here, so growing a
list never moves it. While the words of an object with one owner change, the
model holds them outside of the heap and then places the object at the same
address: nothing else points to it, so nothing can tell.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- The address of the object a value points to. -/
def FlatVal.ptr? : FlatVal → Option Nat
  | .tagged .ptr p => some p
  | _ => none

namespace ItemHeader

/-- The words an item takes in the list. -/
def arity : ItemHeader → Nat
  | .tagged _ _ k => k
  | .record _ k => k

def kind : ItemHeader → ObjKind
  | .tagged .. => .tagged
  | .record .. => .record

/-- An item with these fields as an object of its own. -/
def payload : ItemHeader → List FlatVal → FlatPayload
  | .tagged tid ord _, fs => .tagged tid ord fs none
  | .record sid _, fs => .record sid fs

/-- What the items of a flat list can be: anything but lists, with one to eight
fields. -/
def Ok (lt : Nat) (hd : ItemHeader) : Prop :=
  1 ≤ hd.arity ∧ hd.arity ≤ 8 ∧ ∀ ord k, hd ≠ .tagged lt ord k

/-- Whether a list that starts with such an item is flat: `sole` tells the tags
that are the only one of their type, such as that of tuples. -/
def picksFlat (sole : Nat → Bool) : ItemHeader → Bool
  | .tagged tid _ _ => sole tid
  | .record _ _ => true

end ItemHeader

/-- The header of an object that a flat list could take apart (Rust
`item_header`): a record or tagged object without a cell layout. -/
def FlatPayload.header (lt : Nat) : FlatPayload → Option ItemHeader
  | .tagged tid ord fs none =>
      if tid ≠ lt ∧ 1 ≤ fs.length ∧ fs.length ≤ 8 then some (.tagged tid ord fs.length) else none
  | .record sid fs =>
      if 1 ≤ fs.length ∧ fs.length ≤ 8 then some (.record sid fs.length) else none
  | _ => none

/-- The payload of an ordinary list. -/
def ordList (lt : Nat) (items : List FlatVal) : FlatPayload := .tagged lt items.length items none

/-- How many items a list has. -/
def FlatPayload.len : FlatPayload → Nat
  | .flatList _ n _ => n
  | pl => pl.children.length

/-- A list with `more` words after its own, those of `m` items. -/
def FlatPayload.extended (lt : Nat) : FlatPayload → Nat → List FlatVal → FlatPayload
  | .flatList hd n ws, m, more => .flatList hd (n + m) (ws ++ more)
  | pl, _, more => ordList lt (pl.children ++ more)

namespace FlatHeap

/-- What the object `v` points to holds. -/
def payloadOf (h : FlatHeap) (v : FlatVal) : Option FlatPayload :=
  v.ptr?.bind fun p => (h.get p).map (·.payload)

/-- The values the object `v` points to owns. -/
def fieldsOf (h : FlatHeap) (v : FlatVal) : List FlatVal :=
  ((h.payloadOf v).map (·.children)).getD []

/-- The number of items of the list `v`. -/
def lenOf (h : FlatHeap) (v : FlatVal) : Nat := ((h.payloadOf v).map (·.len)).getD 0

def headerOf (lt : Nat) (h : FlatHeap) (v : FlatVal) : Option ItemHeader :=
  (h.payloadOf v).bind (·.header lt)

/-- The count of the object at `p`, or 0 when there is none. -/
def rcOf (h : FlatHeap) (p : Nat) : Nat := ((h.get p).map (·.rc)).getD 0

def dupVals (h : FlatHeap) (vs : List FlatVal) : FlatHeap := vs.foldl (fun acc v => acc.dupVal v) h

/-- Drops `vs`. A chain of drops frees another object at each step, so it is no
longer than the heap has objects. -/
def release (h : FlatHeap) (vs : List FlatVal) : FlatHeap := h.dropVals h.slots.length vs

/-- `h` with the object `s` at the free address `p`. -/
def place (h : FlatHeap) (p : Nat) (s : FlatSlot) : FlatHeap := { h with slots := (p, s) :: h.slots }

/-- Another payload for the object at `p`, which keeps its address and count. -/
def setPayload (h : FlatHeap) (p : Nat) (kind : ObjKind) (pl : FlatPayload) : FlatHeap :=
  h.set p ⟨kind, h.rcOf p, pl⟩

/-- Gives up one pointer to an object and gets its fields instead (Rust
`take_apart`). The last owner moves the fields and frees the object; others
copy them, each counted once more. -/
def takeApart (h : FlatHeap) (v : FlatVal) : FlatHeap × List FlatVal :=
  match v.ptr? with
  | none => (h, [])
  | some p =>
      if h.rcOf p = 1 then (h.remove p, h.fieldsOf v)
      else ((h.dupVals (h.fieldsOf v)).release [v], h.fieldsOf v)

def takeApartAll : FlatHeap → List FlatVal → FlatHeap × List (List FlatVal)
  | h, [] => (h, [])
  | h, v :: vs =>
      let (h₁, fs) := h.takeApart v
      let (h₂, fss) := h₁.takeApartAll vs
      (h₂, fs :: fss)

/-- The header all `items` have in common, if a list of them is flat (Rust
`shared_header`). -/
def sharedHeader (lt : Nat) (sole : Nat → Bool) (h : FlatHeap) : List FlatVal → Option ItemHeader
  | [] => none
  | v :: vs => (h.headerOf lt v).filter fun hd =>
      hd.picksFlat sole && vs.all fun w => h.headerOf lt w = some hd

/-- A new list that takes `items` (Rust `alloc_list` and `alloc_flat_items`):
flat when they have a header in common. -/
def makeList (lt : Nat) (sole : Nat → Bool) (h : FlatHeap) (items : List FlatVal) :
    FlatHeap × FlatVal :=
  match h.sharedHeader lt sole items with
  | some hd =>
      let (h₁, fss) := h.takeApartAll items
      h₁.alloc .flatList (.flatList hd items.length fss.flatten)
  | none => h.alloc .tagged (ordList lt items)

/-- Item `i` of the list at `p`, which keeps it (Rust `item`): of a flat list a
new object with copies of the fields, each counted once more. -/
def readItem (h : FlatHeap) (p i : Nat) : FlatHeap × FlatVal :=
  match h.payloadOf (.ptr p) with
  | some (.flatList hd _ ws) =>
      (h.dupVals (itemAt hd.arity ws i)).alloc hd.kind (hd.payload (itemAt hd.arity ws i))
  | some pl => (h.dupVal (pl.children.getD i .unit), pl.children.getD i .unit)
  | none => (h, .unit)

/-- An object for each item, which gets its fields. -/
def allocItems (hd : ItemHeader) : FlatHeap → List (List FlatVal) → FlatHeap × List FlatVal
  | h, [] => (h, [])
  | h, fs :: fss =>
      let (h₁, v) := h.alloc hd.kind (hd.payload fs)
      let (h₂, vs) := h₁.allocItems hd fss
      (h₂, v :: vs)

/-- Turns the list at `p` into an ordinary one, whoever has it (Rust
`box_items`): it keeps its address and count, and a new object for each item
gets the fields of that item. -/
def boxItems (lt : Nat) (h : FlatHeap) (p : Nat) : FlatHeap :=
  match h.payloadOf (.ptr p) with
  | some (.flatList hd n ws) =>
      let (h₁, items) := (h.setPayload p .tagged (ordList lt [])).allocItems hd (chunks hd.arity n ws)
      h₁.setPayload p .tagged (ordList lt items)
  | _ => h

/-- Whether the object `v` can hold the next item with this header: nothing
else has it, and it has that header itself (Rust `usable_spare`). -/
def usable (lt : Nat) (h : FlatHeap) (hd : ItemHeader) (v : FlatVal) : Bool :=
  v.ptr?.any fun q => h.rcOf q = 1 ∧ h.headerOf lt v = some hd

/-- Item `i` of the list at `p`, which keeps it, and an object for the next
such call (Rust `lend_item`). An iterator does so: when nothing has kept the
object of an earlier item, `spare`, the fields of the next item replace the
ones it holds. -/
def lendItem (lt : Nat) (h : FlatHeap) (p i : Nat) (spare : FlatVal) :
    FlatHeap × FlatVal × FlatVal :=
  match h.payloadOf (.ptr p) with
  | some (.flatList hd _ ws) =>
      if h.usable lt hd spare then
        let (h₁, old) := h.takeApart spare
        let h₂ := (h₁.release old).dupVals (itemAt hd.arity ws i)
        let h₃ := h₂.place (spare.ptr?.getD 0) ⟨hd.kind, 1, hd.payload (itemAt hd.arity ws i)⟩
        (h₃.dupVal spare, spare, spare)
      else
        let (h₁, item) := h.readItem p i
        ((h₁.release [spare]).dupVal item, item, item)
  | _ => let (h₁, item) := h.readItem p i; (h₁, item, spare)

/-- An object that takes the fields `item`: `spare` when it can hold them, whose
own words are overwritten, not released, else a new one. Returns it and what is
left of `spare`. -/
def fillObject (lt : Nat) (h : FlatHeap) (hd : ItemHeader) (item : List FlatVal)
    (spare : FlatVal) : FlatHeap × FlatVal × FlatVal :=
  if h.usable lt hd spare then
    ((h.takeApart spare).1.place (spare.ptr?.getD 0) ⟨hd.kind, 1, hd.payload item⟩, spare, .unit)
  else
    let (h₁, v) := h.alloc hd.kind (hd.payload item)
    (h₁, v, spare)

/-- The ordinary list at `p`, which has one owner, with a unit value in place of
its item `i`. -/
def takeObject (lt : Nat) (h : FlatHeap) (p i : Nat) : FlatHeap :=
  (h.remove p).place p ⟨.tagged, 1, ordList lt ((h.fieldsOf (.ptr p)).set i .unit)⟩

/-- Takes item `i` out of the list at `p`, which has one owner, and leaves unit
values in its place (Rust `take_item`). The object `spare` holds the item when
it can. Returns the item and what is left of `spare`. -/
def takeItem (lt : Nat) (h : FlatHeap) (p i : Nat) (spare : FlatVal) :
    FlatHeap × FlatVal × FlatVal :=
  match h.payloadOf (.ptr p) with
  | some (.flatList hd n ws) =>
      let hole := List.replicate hd.arity FlatVal.unit
      ((h.remove p).place p ⟨.flatList, 1, .flatList hd n (putAt hd.arity ws i hole)⟩).fillObject
        lt hd (itemAt hd.arity ws i) spare
  | _ => (h.takeObject lt p i, (h.fieldsOf (.ptr p)).getD i .unit, spare)

/-- Puts `item` in place `i` of the ordinary list at `p`, which has one owner,
and releases what was there. -/
def putObject (lt : Nat) (h : FlatHeap) (p i : Nat) (item : FlatVal) : FlatHeap :=
  let items := h.fieldsOf (.ptr p)
  ((h.remove p).release [items.getD i .unit]).place p ⟨.tagged, 1, ordList lt (items.set i item)⟩

/-- Puts `item` in place `i` of the list at `p`, which has one owner, and
releases what was there (Rust `put_item`). An item with another header first
turns the list into an ordinary one. When there is no `spare` yet, the object
of an item that nothing else has becomes it, with unit values for fields.
Returns the spare object. -/
def putItem (lt : Nat) (h : FlatHeap) (p i : Nat) (item spare : FlatVal) : FlatHeap × FlatVal :=
  match h.payloadOf (.ptr p) with
  | some (.flatList hd n ws) =>
      if h.headerOf lt item = some hd then
        let h₁ := (h.remove p).release (itemAt hd.arity ws i)
        let (h₂, fs) := h₁.takeApart item
        let h₃ := h₂.place p ⟨.flatList, 1, .flatList hd n (putAt hd.arity ws i fs)⟩
        if spare.ptr? = none ∧ h₁.usable lt hd item then
          (h₃.place (item.ptr?.getD 0)
            ⟨hd.kind, 1, hd.payload (List.replicate hd.arity .unit)⟩, item)
        else (h₃, spare)
      else ((h.boxItems lt p).putObject lt p i item, spare)
  | _ => (h.putObject lt p i item, spare)

/-- Whether the items at `r` can follow those at `p` as they are (Rust
`align_layouts`): both lists have one layout, or the one at `p` is flat and can
take the items of the other apart. -/
def joinable (lt : Nat) (h : FlatHeap) (p r : Nat) : Bool :=
  match h.payloadOf (.ptr p), h.payloadOf (.ptr r) with
  | some (.flatList hd _ _), some (.flatList hd' _ _) => hd = hd'
  | some (.flatList hd _ _), _ => (h.fieldsOf (.ptr r)).all fun v => h.headerOf lt v = some hd
  | _, some (.flatList _ _ _) => false
  | _, _ => true

/-- `takeApart` for the list at `r` whose items go after those of the list at
`p`, and the words they have there. -/
def takeTail (h : FlatHeap) (p r : Nat) : FlatHeap × List FlatVal :=
  match h.payloadOf (.ptr p), h.payloadOf (.ptr r) with
  | some (.flatList _ _ _), some (.tagged _ _ _ _) =>
      let (h₁, items) := h.takeApart (.ptr r)
      let (h₂, fss) := h₁.takeApartAll items
      (h₂, fss.flatten)
  | _, _ => h.takeApart (.ptr r)

/-- Adds the words `more` of `m` items to the list at `p`: in place when it has
one owner, else to a new list with copies of its words. -/
def extend (lt : Nat) (h : FlatHeap) (p m : Nat) (more : List FlatVal) : FlatHeap × FlatVal :=
  match h.get p with
  | some s =>
      let h₁ := (h.takeApart (.ptr p)).1
      if s.rc = 1 then (h₁.place p ⟨s.kind, 1, s.payload.extended lt m more⟩, .ptr p)
      else h₁.alloc s.kind (s.payload.extended lt m more)
  | none => (h, .unit)

/-- The items of the list at `p`, then those of the list at `r`; takes both
lists (Rust `list_concat_owned`). -/
def append (lt : Nat) (h : FlatHeap) (p r : Nat) : FlatHeap × FlatVal :=
  if h.lenOf (.ptr p) = 0 then (h.release [.ptr p], .ptr r)
  else if h.lenOf (.ptr r) = 0 then (h.release [.ptr r], .ptr p)
  else
    let h₀ := if h.joinable lt p r then h else (h.boxItems lt p).boxItems lt r
    let (h₁, more) := h₀.takeTail p r
    h₁.extend lt p (h.lenOf (.ptr r)) more

/-! ## No operation allocates a string -/

private theorem foldl_stringAllocs {f : FlatHeap → FlatVal → FlatHeap}
    (hf : ∀ h v, (f h v).stringAllocs = h.stringAllocs) (vs : List FlatVal) (h : FlatHeap) :
    (vs.foldl f h).stringAllocs = h.stringAllocs := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => exact (ih _).trans (hf h v)

private theorem dropVal_stringAllocs (fuel : Nat) (h : FlatHeap) (v : FlatVal) :
    (h.dropVal fuel v).stringAllocs = h.stringAllocs := by
  induction fuel generalizing h v with
  | zero => unfold dropVal; split <;> rfl
  | succ fuel ih =>
      unfold dropVal
      split
      · split
        · contradiction
        · rename_i hf
          cases hf
          split
          · rfl
          · split
            · exact foldl_stringAllocs ih _ _
            · rfl
      · rfl

private theorem release_stringAllocs (h : FlatHeap) (vs : List FlatVal) :
    (h.release vs).stringAllocs = h.stringAllocs :=
  foldl_stringAllocs (dropVal_stringAllocs _) vs h

private theorem dupVals_stringAllocs (h : FlatHeap) (vs : List FlatVal) :
    (h.dupVals vs).stringAllocs = h.stringAllocs :=
  foldl_stringAllocs flatDup_zero_string_allocs vs h

private theorem takeApart_stringAllocs (h : FlatHeap) (v : FlatVal) :
    (h.takeApart v).1.stringAllocs = h.stringAllocs := by
  unfold takeApart
  split
  · rfl
  · split
    · rfl
    · exact (release_stringAllocs _ _).trans (dupVals_stringAllocs _ _)

private theorem takeApartAll_stringAllocs (vs : List FlatVal) (h : FlatHeap) :
    (h.takeApartAll vs).1.stringAllocs = h.stringAllocs := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => exact (ih _).trans (takeApart_stringAllocs h v)

private theorem allocItems_stringAllocs (hd : ItemHeader) (fss : List (List FlatVal))
    (h : FlatHeap) : (h.allocItems hd fss).1.stringAllocs = h.stringAllocs := by
  induction fss generalizing h with
  | nil => rfl
  | cons fs fss ih => exact ih _

theorem makeList_zero_string_allocs (lt : Nat) (sole : Nat → Bool) (h : FlatHeap)
    (items : List FlatVal) : (h.makeList lt sole items).1.stringAllocs = h.stringAllocs := by
  unfold makeList
  split
  · exact takeApartAll_stringAllocs items h
  · rfl

theorem readItem_zero_string_allocs (h : FlatHeap) (p i : Nat) :
    (h.readItem p i).1.stringAllocs = h.stringAllocs := by
  unfold readItem
  split
  · exact dupVals_stringAllocs h _
  · exact flatDup_zero_string_allocs h _
  · rfl

theorem boxItems_zero_string_allocs (lt : Nat) (h : FlatHeap) (p : Nat) :
    (h.boxItems lt p).stringAllocs = h.stringAllocs := by
  unfold boxItems
  split
  · exact allocItems_stringAllocs _ _ _
  · rfl

theorem lendItem_zero_string_allocs (lt : Nat) (h : FlatHeap) (p i : Nat) (spare : FlatVal) :
    (h.lendItem lt p i spare).1.stringAllocs = h.stringAllocs := by
  unfold lendItem
  split
  · split
    · exact (flatDup_zero_string_allocs _ _).trans ((dupVals_stringAllocs _ _).trans
        ((release_stringAllocs _ _).trans (takeApart_stringAllocs h spare)))
    · exact (flatDup_zero_string_allocs _ _).trans
        ((release_stringAllocs _ _).trans (readItem_zero_string_allocs h p i))
  · exact readItem_zero_string_allocs h p i

theorem takeItem_zero_string_allocs (lt : Nat) (h : FlatHeap) (p i : Nat) (spare : FlatVal) :
    (h.takeItem lt p i spare).1.stringAllocs = h.stringAllocs := by
  unfold takeItem
  split
  · unfold fillObject
    dsimp only
    split
    · exact takeApart_stringAllocs _ spare
    · rfl
  · rfl

theorem putItem_zero_string_allocs (lt : Nat) (h : FlatHeap) (p i : Nat) (item spare : FlatVal) :
    (h.putItem lt p i item spare).1.stringAllocs = h.stringAllocs := by
  unfold putItem
  split
  · split
    · dsimp only
      split <;> exact (takeApart_stringAllocs _ item).trans (release_stringAllocs _ _)
    · exact (release_stringAllocs _ _).trans (boxItems_zero_string_allocs lt h p)
  · exact release_stringAllocs _ _

theorem append_zero_string_allocs (lt : Nat) (h : FlatHeap) (p r : Nat) :
    (h.append lt p r).1.stringAllocs = h.stringAllocs := by
  have tail : ∀ h : FlatHeap, (h.takeTail p r).1.stringAllocs = h.stringAllocs := fun h => by
    unfold takeTail
    split
    · exact (takeApartAll_stringAllocs _ _).trans (takeApart_stringAllocs h _)
    · exact takeApart_stringAllocs h _
  have ext : ∀ (h : FlatHeap) m more, (h.extend lt p m more).1.stringAllocs = h.stringAllocs :=
    fun h m more => by
      unfold extend
      split
      · split <;> exact takeApart_stringAllocs h _
      · rfl
  unfold append
  split
  · exact release_stringAllocs _ _
  · split
    · exact release_stringAllocs _ _
    · refine (ext _ _ _).trans ((tail _).trans ?_)
      split
      · rfl
      · exact (boxItems_zero_string_allocs lt _ r).trans (boxItems_zero_string_allocs lt h p)

end FlatHeap

end Flick.FlatHeap
