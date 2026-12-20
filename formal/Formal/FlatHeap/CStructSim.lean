import Formal.FlatHeap.Sim

/-!
# C Struct Simulation (`Formal.FlatHeap.CStructSim`)

The Engine stores a plain-data `@c "struct"` as C bytes plus owned boxes
(`FlatPayload.cStruct`), while the Reference keeps an ordinary tagged cell or
record for it. Constructing a C struct alongside that cell or record preserves
`FlatSim` (`constructCStruct_preserves_flatSim`,
`constructCStructRecord_preserves_flatSim`), and projecting a field reads back
a value related to the Reference field (`cStructField_sim`).
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

private theorem All₂.length_eq {α β : Type} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hrest => by simp [hrest.length_eq]

private theorem All₂.mem_zip {α β : Type} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → ∀ {a b}, (a, b) ∈ xs.zip ys → r a b
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons hab hrest, _, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact hab
      · exact hrest.mem_zip h

private theorem All₂.of_getElem? {α β : Type} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → r a b) → All₂ r xs ys
  | [], [], _, _ => .nil
  | a :: xs, b :: ys, hl, h =>
      .cons (h 0 a b rfl rfl)
        (of_getElem? (by simpa using hl) fun i a' b' ha hb => h (i + 1) a' b' ha hb)
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

/-- Every field of a constructed C struct reads back as the value it was built
from, and its box agrees with the constructed bytes. -/
theorem constructCStruct_fieldsSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {hflat hflat' : FlatHeap}
    (hkeep : ∀ {p s}, hflat.get p = some s → hflat'.get p = some s)
    {lay : CLay} (hwf : lay.WF) {fs : List Val} {ffs : List FlatVal}
    (hfs : All₂ (ValSim ρ tagOfId shapeFields hflat') fs ffs)
    (hty : All₂ (fun fd v => CTyped hflat fd.2 v) lay.fields ffs) :
    CFieldsSim ρ tagOfId shapeFields hflat' lay
      (hflat.writeFields (List.replicate lay.size 0) (lay.fields.zip ffs)) (ffs.map boxOf) fs := by
  have hlf := hty.length_eq
  have hbytes := readAt_writeFields_mem hflat (lay.fields.zip ffs) (List.replicate lay.size 0)
    (fun e he => ⟨fieldBytes_length (hty.mem_zip he),
      by simpa using hwf.fit _ (List.of_mem_zip he).1⟩)
    (List.pairwise_map.mp (by
      rw [List.map_fst_zip (l₁ := lay.fields) (l₂ := ffs) (by omega)]; exact hwf.disjoint))
  refine All₂.of_getElem? (by simp [hfs.length_eq]) fun i v j hv hj => ?_
  have hi : i < lay.fields.length := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    rw [hfs.length_eq] at this
    omega
  simp only [List.length_map, List.getElem?_eq_some_iff, List.getElem_range] at hj
  obtain ⟨-, rfl⟩ := hj
  have hfd := List.getElem?_eq_getElem hi
  obtain ⟨fv, hfv, hvs⟩ := hfs.getElem? i hv
  obtain ⟨fv', hfv', htyp⟩ := hty.getElem? i hfd
  rw [hfv] at hfv'
  cases hfv'
  have hbx : (ffs.map boxOf)[i]? = some (boxOf fv) := by simp [hfv]
  have hb := hbytes _ (List.mem_of_getElem?
    (List.getElem?_zip_eq_some (z := (lay.fields[i], fv)).mpr ⟨hfd, hfv⟩))
  exact ⟨fv, cField_of_typed hfd hbx htyp hb, hvs, cBoxedAgrees_of_typed hkeep hfd hbx htyp hb⟩

/-- Fresh allocation keeps every existing flat slot. -/
private theorem FlatSim.get_alloc_keep {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat) (kind : ObjKind) (payload : FlatPayload) :
    ∀ {p s}, hflat.get p = some s → (hflat.alloc kind payload).1.get p = some s := fun hp => by
  rw [FlatHeap.get_alloc_ne _ _ _ (Nat.ne_of_lt (hsim.flatBound hp))]
  exact hp

/-- Constructing a positional C struct alongside the Reference's ordinary
tagged cell for it preserves `FlatSim` with zero string allocations. -/
theorem constructCStruct_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (lay : CLay) (hwf : lay.WF) (tag tid : Nat) (hkind : lay.kind = .tagged tid)
    (htag : tagOfId tid = tag) (fs : List Val) (ffs : List FlatVal)
    (hfs : All₂ (ValSim ρ tagOfId shapeFields hflat) fs ffs)
    (hty : All₂ (fun fd v => CTyped hflat fd.2 v) lay.fields ffs) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    FlatSim tagOfId shapeFields ρ'
      (href.alloc (.tagged tag fs.length fs none)).1 (hflat.constructCStruct lay ffs).1 ∧
    (hflat.constructCStruct lay ffs).1.stringAllocs = hflat.stringAllocs := by
  intro ρ'
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := fun {p id} hp => by
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.domBound hp)
    simp [ρ', hne, hp]
  have hkeep : ∀ {p s}, hflat.get p = some s →
      (hflat.constructCStruct lay ffs).1.get p = some s := hsim.get_alloc_keep _ _
  exact alloc_preserves_flatSim hsim _ _ _
    ⟨by simp [hkind, CKind.objKind], ⟨tid, hkind, htag⟩, rfl, rfl,
      constructCStruct_fieldsSim hkeep hwf
        (forall₂_valSim_mono hext (fun hp => ⟨_, hkeep hp⟩) hfs) hty⟩

/-- Constructing a record C struct alongside the Reference's ordinary record
for it, labelled by the layout's shape, preserves `FlatSim` with zero string
allocations. -/
theorem constructCStructRecord_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (lay : CLay) (hwf : lay.WF) (sid : Nat)
    (hkind : lay.kind = .record sid ∨ lay.kind = .taggedRecord sid)
    (rfs : List (Nat × Val)) (hsh : shapeFields sid = some (rfs.map Prod.fst))
    (ffs : List FlatVal)
    (hfs : All₂ (ValSim ρ tagOfId shapeFields hflat) (rfs.map Prod.snd) ffs)
    (hty : All₂ (fun fd v => CTyped hflat fd.2 v) lay.fields ffs) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    FlatSim tagOfId shapeFields ρ'
      (href.alloc (.record rfs)).1 (hflat.constructCStruct lay ffs).1 ∧
    (hflat.constructCStruct lay ffs).1.stringAllocs = hflat.stringAllocs := by
  intro ρ'
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := fun {p id} hp => by
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.domBound hp)
    simp [ρ', hne, hp]
  have hkeep : ∀ {p s}, hflat.get p = some s →
      (hflat.constructCStruct lay ffs).1.get p = some s := hsim.get_alloc_keep _ _
  exact alloc_preserves_flatSim hsim _ _ _
    ⟨by rcases hkind with h | h <;> simp [h, CKind.objKind], ⟨sid, hkind, hsh⟩,
      constructCStruct_fieldsSim hkeep hwf
        (forall₂_valSim_mono hext (fun hp => ⟨_, hkeep hp⟩) hfs) hty⟩

/-- Projecting field `i` of a C struct (Rust `CStructData::field`) that
simulates a Reference tagged cell reads back a value related to the cell's
field `i`. -/
theorem cStructField_sim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    {id : ObjId} {e : HeapEntry} {tag ord : Nat} {fs : List Val} {lay : Option CellLayout}
    (hid : href.get id = some e) (hobj : e.obj = .tagged tag ord fs lay)
    {p : Nat} (hp : ρ p = some id) {s : FlatSlot} {cl : CLay} {bytes : List UInt8}
    {boxed : List FlatVal} (hs : hflat.get p = some s) (hpl : s.payload = .cStruct cl bytes boxed)
    {i : Nat} {v : Val} (hv : fs[i]? = some v) :
    ∃ fv, cField cl bytes boxed i = some fv ∧ ValSim ρ tagOfId shapeFields hflat v fv := by
  obtain ⟨p', s', hp', hs', -, hslot⟩ := hsim.correspond hid
  cases hsim.mapInj hp' hp
  rw [hs] at hs'
  cases hs'
  simp only [SlotSim, hobj, hpl] at hslot
  obtain ⟨j, hj, fv, hf, hvs, -⟩ := hslot.2.2.2.2.getElem? i hv
  simp only [List.getElem?_eq_some_iff, List.getElem_range] at hj
  obtain ⟨-, rfl⟩ := hj
  exact ⟨fv, hf, hvs⟩

end Flick.FlatHeap
