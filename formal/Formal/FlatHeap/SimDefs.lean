import Formal.FlatHeap.CStruct

/-!
# FlatHeap Simulation Relation Definitions & Map Lemmas (`Formal.FlatHeap.SimDefs`)

Core value/slot/heap simulation relation (`ValSim`, `SlotSim`, `FlatSim`),
monotonicity under heap/map extension, and `FlatHeap`/`Heap` lookup lemmas
used by `Formal.FlatHeap.Sim`.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- Lightweight 2-list relation used throughout `FlatHeap.Sim`. -/
inductive All₂ {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : All₂ r [] []
  | cons : {a : α} → {b : β} → {xs : List α} → {ys : List β} →
      r a b → All₂ r xs ys → All₂ r (a :: xs) (b :: ys)

theorem All₂.imp {α β : Type} {r s : α → β → Prop}
    (himpl : ∀ {a : α} {b : β}, r a b → s a b) :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → All₂ s xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (himpl hab) (hrest.imp himpl)

theorem All₂.getElem? {α β : Type} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → ∀ (i : Nat) {a : α},
      xs[i]? = some a → ∃ b, ys[i]? = some b ∧ r a b
  | [], [], .nil, _, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hrest, 0, _, h => by
      simp at h
      subst h
      exact ⟨b, rfl, hab⟩
  | _ :: xs, _ :: ys, .cons _ hrest, i + 1, _, h => by
      simp at h
      exact hrest.getElem? i h

/-- Partial bijection map from flat word indices to reference `ObjId`s. -/
abbrev PtrMap := Nat → Option ObjId

/-- Flat value simulation with respect to `ρ` and boxed `i64` cells in `hflat`. -/
inductive ValSim (ρ : PtrMap) (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat))
    (hflat : FlatHeap) : Val → FlatVal → Prop where
  | unit : ValSim ρ tagOfId shapeFields hflat .unit .unit
  | bool (b : Bool) : ValSim ρ tagOfId shapeFields hflat (.bool b) (.bool b)
  | intSmall (n : Int) (hn : 0 ≤ n) :
      ValSim ρ tagOfId shapeFields hflat (.int n) (.tagged .int n.toNat)
  | intBoxed (n : Int) (p rc : Nat)
      (hp : hflat.get p = some ⟨.i64, rc, .i64 n⟩) :
      ValSim ρ tagOfId shapeFields hflat (.int n) (.ptr p)
  | reuseNull : ValSim ρ tagOfId shapeFields hflat .reuseNull .reuseNull
  | owner (oid : Nat) : ValSim ρ tagOfId shapeFields hflat (.owner oid) (.owner oid)
  | obj {id : ObjId} {p : Nat} :
      ρ p = some id → ValSim ρ tagOfId shapeFields hflat (.obj id) (.ptr p)

/-- Every field of a C struct payload reads back (`cField`) as a value related
to the Reference field, and its box agrees with the struct's bytes. -/
def CFieldsSim (ρ : PtrMap) (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat))
    (hflat : FlatHeap) (lay : CLay) (bytes : List UInt8) (boxed : List FlatVal)
    (fs : List Val) : Prop :=
  All₂ (fun v i => ∃ fv, cField lay bytes boxed i = some fv ∧
      ValSim ρ tagOfId shapeFields hflat v fv ∧ CBoxedAgrees hflat lay bytes boxed i)
    fs (List.range boxed.length)

/-- Object-level simulation between a reference `HeapObj` and a flat `FlatSlot`.
A C struct has cell semantics: the Reference keeps an ordinary tagged cell
(without a cell layout) or record for it. -/
def SlotSim (ρ : PtrMap) (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat))
    (hflat : FlatHeap) (obj : HeapObj) (slot : FlatSlot) : Prop :=
  match obj, slot.payload with
  | .tagged tag ord fs lay, .tagged tid ford ffs flay =>
      slot.kind = .tagged ∧ tagOfId tid = tag ∧ ord = ford ∧ lay = flay ∧
      All₂ (ValSim ρ tagOfId shapeFields hflat) fs ffs
  | .record rfs, .record sid ffs =>
      slot.kind = .record ∧ ∃ fids, shapeFields sid = some fids ∧
      rfs.length = ffs.length ∧
      All₂ (fun (k, rv) (fid, fv) => k = fid ∧ ValSim ρ tagOfId shapeFields hflat rv fv)
        rfs (fids.zip ffs)
  | .closure code cs, .closure fcode fcs =>
      slot.kind = .closure ∧ code = fcode ∧
      All₂ (ValSim ρ tagOfId shapeFields hflat) cs fcs
  | .reuseToken rk cap lay, .reuseToken frk fcap flay =>
      slot.kind = .reuseToken ∧ rk = frk ∧ cap = fcap ∧ lay = flay
  | .tagged tag ord fs lay, .cStruct cl bytes boxed =>
      slot.kind = .tagged ∧ (∃ tid, cl.kind = .tagged tid ∧ tagOfId tid = tag) ∧
      ord = fs.length ∧ lay = none ∧ CFieldsSim ρ tagOfId shapeFields hflat cl bytes boxed fs
  | .record rfs, .cStruct cl bytes boxed =>
      slot.kind = .record ∧
      (∃ sid, (cl.kind = .record sid ∨ cl.kind = .taggedRecord sid) ∧
        shapeFields sid = some (rfs.map Prod.fst)) ∧
      CFieldsSim ρ tagOfId shapeFields hflat cl bytes boxed (rfs.map Prod.snd)
  | o, .cold co => slot.kind = .cold ∧ o = co
  | _, _ => False

/-- Heap simulation invariant between Reference `Heap` and Engine `FlatHeap`. -/
structure FlatSim (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat))
    (ρ : PtrMap) (href : Heap) (hflat : FlatHeap) : Prop where
  mapInj : ∀ {p₁ p₂ id}, ρ p₁ = some id → ρ p₂ = some id → p₁ = p₂
  domBound : ∀ {p id}, ρ p = some id → p < hflat.nextPtr
  rangeBound : ∀ {p id}, ρ p = some id → id < href.nextId
  flatBound : ∀ {p s}, hflat.get p = some s → p < hflat.nextPtr
  refBound : ∀ {id e}, href.get id = some e → id < href.nextId
  correspond : ∀ {id e}, href.get id = some e →
    ∃ p s, ρ p = some id ∧ hflat.get p = some s ∧ s.rc = e.rc ∧
      SlotSim ρ tagOfId shapeFields hflat e.obj s

/-- `FlatSim` holds on empty heaps. -/
theorem flatSim_empty (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat)) :
    FlatSim tagOfId shapeFields (fun _ => none) Heap.empty FlatHeap.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; simp at h
  · intro _ _ h; simp at h
  · intro _ _ h; simp at h
  · intro _ _ h; simp [FlatHeap.empty, FlatHeap.get] at h
  · intro _ _ h; simp [Heap.empty, Heap.get] at h
  · intro _ _ h; simp [Heap.empty, Heap.get] at h

/-- Value relation is monotone when extending `ρ` and preserving boxed `i64` payloads. -/
theorem valSim_mono {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ ρ' : PtrMap} {hflat hflat' : FlatHeap}
    (hext : ∀ {p id}, ρ p = some id → ρ' p = some id)
    (hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩)
    {v : Val} {fv : FlatVal} (h : ValSim ρ tagOfId shapeFields hflat v fv) :
    ValSim ρ' tagOfId shapeFields hflat' v fv := by
  induction h with
  | unit => exact .unit
  | bool b => exact .bool b
  | intSmall n hn => exact .intSmall n hn
  | intBoxed n p rc hp =>
      obtain ⟨rc', hfp'⟩ := hi64 hp
      exact .intBoxed n p rc' hfp'
  | reuseNull => exact .reuseNull
  | owner oid => exact .owner oid
  | obj hp => exact .obj (hext hp)

theorem forall₂_valSim_mono {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ ρ' : PtrMap} {hflat hflat' : FlatHeap}
    (hext : ∀ {p id}, ρ p = some id → ρ' p = some id)
    (hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩)
    {vs : List Val} {fvs : List FlatVal}
    (h : All₂ (ValSim ρ tagOfId shapeFields hflat) vs fvs) :
    All₂ (ValSim ρ' tagOfId shapeFields hflat') vs fvs :=
  h.imp (fun hab => valSim_mono hext hi64 hab)

theorem forall₂_record_mono {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ ρ' : PtrMap} {hflat hflat' : FlatHeap}
    (hext : ∀ {p id}, ρ p = some id → ρ' p = some id)
    (hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩) :
    ∀ {rfs : List (Nat × Val)} {zipped : List (Nat × FlatVal)},
      All₂ (fun (k, rv) (fid, fv) => k = fid ∧ ValSim ρ tagOfId shapeFields hflat rv fv)
        rfs zipped →
      All₂ (fun (k, rv) (fid, fv) => k = fid ∧ ValSim ρ' tagOfId shapeFields hflat' rv fv)
        rfs zipped := by
  intro rfs zipped h
  exact h.imp (fun hab => ⟨hab.1, valSim_mono hext hi64 hab.2⟩)

theorem cFieldsSim_mono {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ ρ' : PtrMap} {hflat hflat' : FlatHeap}
    (hext : ∀ {p id}, ρ p = some id → ρ' p = some id)
    (hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩)
    (hcs : ∀ {p k rc l bs bx}, hflat.get p = some ⟨k, rc, .cStruct l bs bx⟩ →
      ∃ rc', hflat'.get p = some ⟨k, rc', .cStruct l bs bx⟩)
    {lay : CLay} {bytes : List UInt8} {boxed : List FlatVal} {fs : List Val}
    (h : CFieldsSim ρ tagOfId shapeFields hflat lay bytes boxed fs) :
    CFieldsSim ρ' tagOfId shapeFields hflat' lay bytes boxed fs :=
  h.imp fun ⟨fv, hf, hv, ha⟩ => ⟨fv, hf, valSim_mono hext hi64 hv, cBoxedAgrees_mono hi64 hcs ha⟩

/-- Object-level simulation is monotone under pointer extension that keeps
boxed `i64` cells and C struct payloads (a C struct's boxes are checked
against its bytes). -/
theorem slotSim_mono {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ ρ' : PtrMap} {hflat hflat' : FlatHeap}
    (hext : ∀ {p id}, ρ p = some id → ρ' p = some id)
    (hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩)
    (hcs : ∀ {p k rc l bs bx}, hflat.get p = some ⟨k, rc, .cStruct l bs bx⟩ →
      ∃ rc', hflat'.get p = some ⟨k, rc', .cStruct l bs bx⟩)
    {obj : HeapObj} {slot : FlatSlot}
    (h : SlotSim ρ tagOfId shapeFields hflat obj slot) :
    SlotSim ρ' tagOfId shapeFields hflat' obj slot := by
  cases obj <;> cases hpl : slot.payload <;> simp only [SlotSim, hpl] at h ⊢
  all_goals try exact h
  · obtain ⟨hk, htid, hord, hlay, hfs⟩ := h
    exact ⟨hk, htid, hord, hlay, forall₂_valSim_mono hext hi64 hfs⟩
  · obtain ⟨hk, htid, hord, hlay, hfs⟩ := h
    exact ⟨hk, htid, hord, hlay, cFieldsSim_mono hext hi64 hcs hfs⟩
  · obtain ⟨hk, fids, hsh, hlen, hzip⟩ := h
    exact ⟨hk, fids, hsh, hlen, forall₂_record_mono hext hi64 hzip⟩
  · obtain ⟨hk, hsid, hfs⟩ := h
    exact ⟨hk, hsid, cFieldsSim_mono hext hi64 hcs hfs⟩
  · obtain ⟨hk, hcd, hcs⟩ := h
    exact ⟨hk, hcd, forall₂_valSim_mono hext hi64 hcs⟩

private theorem flat_find?_set_ne (xs : List (Nat × FlatSlot)) {p q : Nat} (s : FlatSlot)
    (hne : q ≠ p) :
    ((p, s) :: xs.filter (fun e => e.1 != p)).find? (fun e => e.1 == q) =
      xs.find? (fun e => e.1 == q) := by
  have hpq : (p == q) = false := beq_false_of_ne (Ne.symm hne)
  simp only [List.find?, hpq]
  clear hpq
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rcases x with ⟨k, v⟩
      by_cases hkq : k == q
      · have hkp : (k != p) = true := by
          have : k = q := beq_iff_eq.mp hkq
          subst this
          exact bne_iff_ne.mpr hne
        simp [hkp, hkq]
      · by_cases hkp : k != p
        · simp [hkp, hkq, ih]
        · simp [hkp, hkq, ih]

private theorem ref_find?_set_ne (xs : List (ObjId × HeapEntry)) {id j : ObjId} (e : HeapEntry)
    (hne : j ≠ id) :
    ((id, e) :: xs.filter (fun p => p.1 != id)).find? (fun p => p.1 == j) =
      xs.find? (fun p => p.1 == j) := by
  have hij : (id == j) = false := beq_false_of_ne (Ne.symm hne)
  simp only [List.find?, hij]
  clear hij
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rcases x with ⟨k, v⟩
      by_cases hkj : k == j
      · have hki : (k != id) = true := by
          have : k = j := beq_iff_eq.mp hkj
          subst this
          exact bne_iff_ne.mpr hne
        simp [hki, hkj]
      · by_cases hki : k != id
        · simp [hki, hkj, ih]
        · simp [hki, hkj, ih]

theorem FlatHeap.alloc_nextPtr (h : FlatHeap) (kind : ObjKind) (payload : FlatPayload) :
    (h.alloc kind payload).1.nextPtr = h.nextPtr + 1 := rfl

theorem Heap.alloc_nextId (h : Heap) (obj : HeapObj) :
    (h.alloc obj).1.nextId = h.nextId + 1 := rfl

theorem FlatHeap.incRc_nextPtr (h : FlatHeap) (p : Nat) :
    (h.incRc p).nextPtr = h.nextPtr := by
  dsimp [FlatHeap.incRc]
  cases h.get p <;> rfl

theorem Heap.incRc_nextId (h : Heap) (id : ObjId) :
    (h.incRc id).nextId = h.nextId := by
  dsimp [Heap.incRc]
  cases h.get id <;> rfl

theorem FlatHeap.get_alloc_self (h : FlatHeap) (kind : ObjKind) (payload : FlatPayload) :
    (h.alloc kind payload).1.get h.nextPtr = some ⟨kind, 1, payload⟩ := by
  simp [FlatHeap.alloc, FlatHeap.get]

theorem FlatHeap.get_alloc_ne (h : FlatHeap) (kind : ObjKind) (payload : FlatPayload) {p : Nat}
    (hne : p ≠ h.nextPtr) :
    (h.alloc kind payload).1.get p = h.get p := by
  have hnp : (h.nextPtr == p) = false := beq_false_of_ne (Ne.symm hne)
  simp [FlatHeap.alloc, FlatHeap.get, hnp]

theorem Heap.get_alloc_self (h : Heap) (obj : HeapObj) :
    (h.alloc obj).1.get h.nextId = some ⟨1, obj⟩ := by
  simp [Heap.alloc, Heap.get]

theorem Heap.get_alloc_ne (h : Heap) (obj : HeapObj) {id : ObjId} (hne : id ≠ h.nextId) :
    (h.alloc obj).1.get id = h.get id := by
  have hni : (h.nextId == id) = false := beq_false_of_ne (Ne.symm hne)
  simp [Heap.alloc, Heap.get, hni]

theorem FlatHeap.get_set_self (h : FlatHeap) (p : Nat) (s : FlatSlot) :
    (h.set p s).get p = some s := by
  simp [FlatHeap.set, FlatHeap.get]

theorem FlatHeap.get_set_ne (h : FlatHeap) {p q : Nat} (s : FlatSlot) (hne : q ≠ p) :
    (h.set p s).get q = h.get q := by
  simp [FlatHeap.set, FlatHeap.get, flat_find?_set_ne _ _ hne]

/-- `incRc` keeps every slot's kind and payload. -/
theorem FlatHeap.get_incRc_keep (h : FlatHeap) (p : Nat) {q : Nat} {s : FlatSlot}
    (hq : h.get q = some s) : ∃ rc', (h.incRc p).get q = some { s with rc := rc' } := by
  unfold FlatHeap.incRc
  cases hgp : h.get p with
  | none => exact ⟨s.rc, hq⟩
  | some sp =>
      by_cases hqp : q = p
      · subst hqp
        rw [hgp] at hq
        cases hq
        exact ⟨_, FlatHeap.get_set_self _ _ _⟩
      · exact ⟨s.rc, by rw [FlatHeap.get_set_ne _ _ hqp]; exact hq⟩

theorem Heap.get_set_self (h : Heap) (id : ObjId) (e : HeapEntry) :
    (h.set id e).get id = some e := by
  simp [Heap.set, Heap.get]

theorem Heap.get_set_ne (h : Heap) {id j : ObjId} (e : HeapEntry) (hne : j ≠ id) :
    (h.set id e).get j = h.get j := by
  simp [Heap.set, Heap.get, ref_find?_set_ne _ _ hne]

end Flick.FlatHeap
