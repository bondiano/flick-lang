import Formal.FlatHeap.Layout
import Formal.FlatHeap.CBytes

/-!
# C Struct Payloads on the Flat Heap (`Formal.FlatHeap.CStruct`)

Mirrors `vm/core/src/flat/c_struct.rs`: the field reader `cField`
(`CStructData::field`), construction `FlatHeap.constructCStruct`
(`construct_c_struct`), and the byte facts behind them: construction writes
each field's bytes where the field reads them back, and field-wise reading
ignores padding.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- Bytes a field type occupies; a nested struct is stored inline. -/
def CTy.width : CTy → Nat
  | .scalar f => f.width
  | .nested l => l.size

/-- The register value of a decoded scalar, as Rust `decode` builds it; `none`
for a field a register cannot hold unboxed (`Int64`, `UInt64`, a `Float64`
whose bits collide with the value tags), which is always boxed. -/
def flatOfScalar : CField → CField.Scalar → Option FlatVal
  | .bool, .bool b => some (.bool b)
  | .int32, .int i => some (.int32 i)
  | .int8, .int i => some (.tagged .smallInt8 (twos 1 i))
  | .int16, .int i => some (.tagged .smallInt16 (twos 2 i))
  | .uint8, .nat n => some (.tagged .smallUInt8 n)
  | .uint16, .nat n => some (.tagged .smallUInt16 n)
  | .uint32, .nat n => some (.tagged .smallUInt32 n)
  | .float32, .nat n => some (.tagged .smallF32 n)
  | .float64, .nat n =>
      if h : (UInt64.ofNat n).toNat / 2 ^ 50 ≠ 16383 then some (.unboxedFloat _ h) else none
  | _, _ => none

/-- Field `i` of a C struct (Rust `CStructData::field`): its boxed object when
it has one, else the immediate decoded from the field's bytes. -/
def cField (lay : CLay) (bytes : List UInt8) (boxed : List FlatVal) (i : Nat) : Option FlatVal :=
  match boxed[i]? with
  | none => none
  | some (.tagged .ptr p) => some (.ptr p)
  | some _ =>
      match lay.fields[i]? with
      | some (off, .scalar f) => flatOfScalar f (f.decode (readAt bytes off f.width))
      | _ => none

/-- Field-wise reading ignores padding: a write that overlaps no field's bytes
changes no field, so structs whose bytes differ only in padding have equal
fields, which is the equality the Engine and the Reference compare by. Floats
are outside the Lean value model, so NaN payloads are not covered here. -/
theorem cField_writeAt_padding {lay : CLay} {bytes v : List UInt8} {off : Nat}
    (boxed : List FlatVal) (hfit : off + v.length ≤ bytes.length)
    (hpad : ∀ fd ∈ lay.fields, off + v.length ≤ fd.1 ∨ fd.1 + fd.2.width ≤ off) (i : Nat) :
    cField lay (writeAt bytes off v) boxed i = cField lay bytes boxed i := by
  simp only [cField]
  cases hf : lay.fields[i]? with
  | none => rfl
  | some fd =>
      obtain ⟨o, ty⟩ := fd
      cases ty with
      | nested _ => rfl
      | scalar f =>
          have hd := hpad _ (List.mem_of_getElem? hf)
          simp only [CTy.width] at hd
          dsimp only
          rw [readAt_writeAt_disjoint (off' := o) (w := f.width) hfit (by omega)]

/-- A boxed field's object agrees with the struct's bytes: a boxed `Int64`
holds the integer its bytes encode, and a nested struct's object is a C struct
of the nested layout whose bytes are the parent's slice. -/
def CBoxedAgrees (h : FlatHeap) (lay : CLay) (bytes : List UInt8) (boxed : List FlatVal)
    (i : Nat) : Prop :=
  match lay.fields[i]?, boxed[i]? with
  | some (off, .scalar .int64), some (.tagged .ptr q) =>
      ∃ rc n, h.get q = some ⟨.i64, rc, .i64 n⟩ ∧ readAt bytes off 8 = encodeInt 8 n
  | some (off, .nested l), some (.tagged .ptr q) =>
      ∃ k rc bx, h.get q = some ⟨k, rc, .cStruct l (readAt bytes off l.size) bx⟩
  | _, _ => True

theorem cBoxedAgrees_mono {h h' : FlatHeap}
    (hi64 : ∀ {p rc n}, h.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', h'.get p = some ⟨.i64, rc', .i64 n⟩)
    (hcs : ∀ {p k rc l bs bx}, h.get p = some ⟨k, rc, .cStruct l bs bx⟩ →
      ∃ rc', h'.get p = some ⟨k, rc', .cStruct l bs bx⟩)
    {lay : CLay} {bytes : List UInt8} {boxed : List FlatVal} {i : Nat}
    (ha : CBoxedAgrees h lay bytes boxed i) : CBoxedAgrees h' lay bytes boxed i := by
  unfold CBoxedAgrees at ha ⊢
  split at ha
  · obtain ⟨rc, n, hq, hb⟩ := ha
    obtain ⟨rc', hq'⟩ := hi64 hq
    exact ⟨rc', n, hq', hb⟩
  · obtain ⟨k, rc, bx, hq⟩ := ha
    obtain ⟨rc', hq'⟩ := hcs hq
    exact ⟨k, rc', bx, hq'⟩
  · trivial

/-- What Rust keeps in `boxed` for a field value: pointers, else `unit`. -/
def boxOf : FlatVal → FlatVal
  | .tagged .ptr p => .ptr p
  | _ => .unit

/-- The scalar a field value carries (Rust `as_*`), read through its box for a
boxed integer or float; small fixed-width values carry their bit patterns. -/
def FlatHeap.scalarOf (h : FlatHeap) : FlatVal → CField.Scalar
  | .unboxedFloat b _ => .nat b.toNat
  | .tagged .bool n => .bool (n != 0)
  | .tagged .int n => .int n
  | .tagged .ptr p =>
      match h.get p with
      | some ⟨_, _, .i64 n⟩ => .int n
      | some ⟨_, _, .u64 n⟩ => .nat n
      | some ⟨_, _, .boxedF64 b⟩ => .nat b.toNat
      | _ => .nat 0
  | .tagged _ n => .nat n

/-- The bytes Rust `encode` writes for field value `v`: a scalar's encoding, or
a nested struct's own C bytes copied inline. -/
def FlatHeap.fieldBytes (h : FlatHeap) : CTy → FlatVal → List UInt8
  | .scalar f, v => f.encode (h.scalarOf v)
  | .nested _, .tagged .ptr p =>
      match h.get p with
      | some ⟨_, _, .cStruct _ bs _⟩ => bs
      | _ => []
  | .nested _, _ => []

/-- Writes each `((offset, type), value)` field's bytes in order. -/
def FlatHeap.writeFields (h : FlatHeap) :
    List UInt8 → List ((Nat × CTy) × FlatVal) → List UInt8
  | acc, [] => acc
  | acc, ((off, ty), v) :: es => h.writeFields (writeAt acc off (h.fieldBytes ty v)) es

/-- The header kind of a C struct: a positional struct is tagged, the record
forms are records. -/
def CKind.objKind : CKind → ObjKind
  | .tagged _ => .tagged
  | _ => .record

/-- Allocates a C struct of `lay` from its field values in value order (Rust
`construct_c_struct`): each field encoded into zeroed bytes of the layout's
size, and pointer fields kept as owned boxes. -/
def FlatHeap.constructCStruct (h : FlatHeap) (lay : CLay) (fields : List FlatVal) :
    FlatHeap × FlatVal :=
  h.alloc lay.kind.objKind
    (.cStruct lay (h.writeFields (List.replicate lay.size 0) (lay.fields.zip fields))
      (fields.map boxOf))

/-- A field value of its field's type, within the kinds the Lean value model
relates (`ValSim`): a `Bool`, a non-negative `Int32`, a boxed `Int64`, or a
nested struct held directly. A field of a tagged-record type holds the tagged
wrapper in the Engine, which this model leaves out. -/
def CTyped (h : FlatHeap) : CTy → FlatVal → Prop
  | .scalar .bool, v => ∃ b, v = .bool b
  | .scalar .int32, v => ∃ i, v = .int32 i ∧ 0 ≤ i ∧ i < 2 ^ 31
  | .scalar .int64, v => ∃ p rc n, v = .ptr p ∧ h.get p = some ⟨.i64, rc, .i64 n⟩
  | .nested l, v => (∀ sid, l.kind ≠ .taggedRecord sid) ∧
      ∃ p k rc bs bx, v = .ptr p ∧ h.get p = some ⟨k, rc, .cStruct l bs bx⟩ ∧ bs.length = l.size
  | _, _ => False

/-- A layout whose fields lie inside its size and do not overlap. -/
structure CLay.WF (lay : CLay) : Prop where
  fit : ∀ fd ∈ lay.fields, fd.1 + fd.2.width ≤ lay.size
  disjoint : lay.fields.Pairwise fun a b => a.1 + a.2.width ≤ b.1 ∨ b.1 + b.2.width ≤ a.1

theorem fieldBytes_length {h : FlatHeap} {ty : CTy} {v : FlatVal} (hty : CTyped h ty v) :
    (h.fieldBytes ty v).length = ty.width := by
  cases ty with
  | scalar f => exact CField.encode_length f _
  | nested l =>
      obtain ⟨-, p, k, rc, bs, bx, rfl, hp, hlen⟩ := hty
      simp [FlatHeap.fieldBytes, FlatVal.ptr, hp, hlen, CTy.width]

/-- Later writes leave a range they do not overlap unchanged. -/
private theorem readAt_writeFields_other (h : FlatHeap) (off w : Nat) :
    ∀ (es : List ((Nat × CTy) × FlatVal)) (acc : List UInt8),
    (∀ e ∈ es, (h.fieldBytes e.1.2 e.2).length = e.1.2.width ∧
      e.1.1 + e.1.2.width ≤ acc.length ∧ (off + w ≤ e.1.1 ∨ e.1.1 + e.1.2.width ≤ off)) →
    readAt (h.writeFields acc es) off w = readAt acc off w
  | [], _, _ => rfl
  | ((o, ty), v) :: es, acc, hes => by
      obtain ⟨hl, hf, hd⟩ := hes _ List.mem_cons_self
      dsimp only at hl hf hd
      simp only [FlatHeap.writeFields]
      rw [readAt_writeFields_other h off w es _ ?_, readAt_writeAt_disjoint (by omega) (by omega)]
      intro e he
      obtain ⟨hl', hf', hd'⟩ := hes e (List.mem_cons_of_mem _ he)
      exact ⟨hl', by rw [writeAt_length (by omega)]; exact hf', hd'⟩

/-- Every field written by `writeFields` reads back its own bytes, given the
fields fit and do not overlap. -/
theorem readAt_writeFields_mem (h : FlatHeap) :
    ∀ (es : List ((Nat × CTy) × FlatVal)) (acc : List UInt8),
    (∀ e ∈ es, (h.fieldBytes e.1.2 e.2).length = e.1.2.width ∧
      e.1.1 + e.1.2.width ≤ acc.length) →
    es.Pairwise (fun a b => a.1.1 + a.1.2.width ≤ b.1.1 ∨ b.1.1 + b.1.2.width ≤ a.1.1) →
    ∀ e ∈ es, readAt (h.writeFields acc es) e.1.1 e.1.2.width = h.fieldBytes e.1.2 e.2
  | [], _, _, _, _, he => absurd he List.not_mem_nil
  | ((o, ty), v) :: es, acc, hes, hpw, e, he => by
      obtain ⟨hl, hf⟩ := hes _ List.mem_cons_self
      dsimp only at hl hf
      rw [List.pairwise_cons] at hpw
      have hlen : (writeAt acc o (h.fieldBytes ty v)).length = acc.length :=
        writeAt_length (by omega)
      simp only [FlatHeap.writeFields]
      rcases List.mem_cons.mp he with rfl | he
      · rw [readAt_writeFields_other h _ _ es _ ?_]
        · dsimp only
          rw [← hl, readAt_writeAt_self (by omega)]
        · intro e he
          obtain ⟨hl', hf'⟩ := hes e (List.mem_cons_of_mem _ he)
          exact ⟨hl', by rw [hlen]; exact hf', hpw.1 e he⟩
      · refine readAt_writeFields_mem h es _ (fun e he => ?_) hpw.2 e he
        obtain ⟨hl', hf'⟩ := hes e (List.mem_cons_of_mem _ he)
        exact ⟨hl', by rw [hlen]; exact hf'⟩

/-- A constructed field reads back as the value it was built from. -/
theorem cField_of_typed {h : FlatHeap} {lay : CLay} {bytes : List UInt8}
    {boxed : List FlatVal} {i off : Nat} {ty : CTy} {v : FlatVal}
    (hfd : lay.fields[i]? = some (off, ty)) (hbx : boxed[i]? = some (boxOf v))
    (hty : CTyped h ty v) (hbytes : readAt bytes off ty.width = h.fieldBytes ty v) :
    cField lay bytes boxed i = some v := by
  rcases ty with f | l
  · cases f <;> simp only [CTyped] at hty
    · obtain ⟨b, rfl⟩ := hty
      have hr : CField.InRange .bool (h.scalarOf (.bool b)) := rfl
      have hu : boxOf (.bool b) = .unit := by cases b <;> rfl
      rw [hu] at hbx
      simp only [CTy.width, FlatHeap.fieldBytes] at hbytes
      simp only [cField, hbx, hfd, FlatVal.unit, hbytes, CField.decode_encode hr]
      cases b <;> rfl
    · obtain ⟨j, rfl, h0, h31⟩ := hty
      simp only [CTy.width, FlatHeap.fieldBytes, FlatVal.int32, FlatHeap.scalarOf,
        Int.toNat_of_nonneg h0] at hbytes
      have hr : CField.InRange .int32 (.int j) :=
        ⟨by simp, by simp [CField.width]; omega, by simp [CField.width]; omega⟩
      simp [cField, hbx, hfd, hbytes, boxOf, FlatVal.int32, FlatVal.unit,
        CField.decode_encode hr, flatOfScalar]
    · obtain ⟨p, rc, n, rfl, -⟩ := hty
      simp [cField, hbx, boxOf, FlatVal.ptr]
  · obtain ⟨-, p, k, rc, bs, bx, rfl, -⟩ := hty
    simp [cField, hbx, boxOf, FlatVal.ptr]

/-- A constructed field's box agrees with the constructed bytes. -/
theorem cBoxedAgrees_of_typed {h h' : FlatHeap}
    (hkeep : ∀ {p s}, h.get p = some s → h'.get p = some s)
    {lay : CLay} {bytes : List UInt8} {boxed : List FlatVal} {i off : Nat} {ty : CTy}
    {v : FlatVal} (hfd : lay.fields[i]? = some (off, ty)) (hbx : boxed[i]? = some (boxOf v))
    (hty : CTyped h ty v) (hbytes : readAt bytes off ty.width = h.fieldBytes ty v) :
    CBoxedAgrees h' lay bytes boxed i := by
  rcases ty with f | l
  · cases f <;> simp only [CTyped] at hty
    · obtain ⟨b, rfl⟩ := hty
      simp [CBoxedAgrees, hfd, hbx, boxOf, FlatVal.bool, FlatVal.unit]
    · obtain ⟨j, rfl, -⟩ := hty
      simp [CBoxedAgrees, hfd, hbx, boxOf, FlatVal.int32, FlatVal.unit]
    · obtain ⟨p, rc, n, rfl, hp⟩ := hty
      simp only [CTy.width, FlatHeap.fieldBytes, FlatVal.ptr, FlatHeap.scalarOf, hp,
        CField.encode] at hbytes
      simp only [CBoxedAgrees, hfd, hbx, boxOf, FlatVal.ptr]
      exact ⟨rc, n, hkeep hp, hbytes⟩
  · obtain ⟨-, p, k, rc, bs, bx, rfl, hp, -⟩ := hty
    simp only [CTy.width, FlatHeap.fieldBytes, FlatVal.ptr, hp] at hbytes
    simp only [CBoxedAgrees, hfd, hbx, boxOf, FlatVal.ptr, hbytes]
    exact ⟨k, rc, bx, hkeep hp⟩

end Flick.FlatHeap
