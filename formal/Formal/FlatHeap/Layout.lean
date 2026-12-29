import Formal.MemoryMachine.State

/-!
# Flat Engine Value Layout & Compact Heap Buffer (`Formal.FlatHeap.Layout`)

Formalizes Option A (#1820) for Engine values and storage:
- `FlatVal`: 8-byte NaN-boxed representation (`Val64`), separating unboxed
  non-colliding floats and NaN-tagged scalars (`unit`, `bool`, `int32`,
  fixed-width small scalars, `reuseNull`, `staticClosure`, `nominal`, `owner`,
  `arenaView`, `ptr`) from 16-byte boxed 64-bit cells (`i64`, `u64`, `boxedF64`);
- `InternEnv`: injective interning tables for `TagId`, `FieldId`, and `ShapeId`;
- `FlatHeap`: compact `u64` word storage with 2-word headers, inline slots for
  tagged values / records / closures / aggregates, and a cold side slab, tracking
  `stringAllocs` cleanly so hot Engine operations are statically and dynamically
  string-allocation-free.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

/-- NaN-boxing high 14-bit tag mask (`0xFFFC_0000_0000_0000` in Rust `layout.rs`). -/
def TAG_SHIFT : Nat := 46
def SUBTAG_SHIFT : Nat := 32

inductive FlatTag where
  | ptr
  | unit
  | bool
  | int
  | smallInt8
  | smallInt16
  | smallUInt8
  | smallUInt16
  | smallUInt32
  | smallF32
  | reuseNull
  | staticClosure
  | owner
  | arenaView
  | nominal
  deriving DecidableEq, Repr, BEq

def FlatTag.code : FlatTag → Nat
  | .ptr => 0
  | .unit => 1
  | .bool => 2
  | .int => 3
  | .smallInt8 => 4
  | .smallInt16 => 5
  | .smallUInt8 => 6
  | .smallUInt16 => 7
  | .smallUInt32 => 8
  | .smallF32 => 9
  | .reuseNull => 10
  | .staticClosure => 11
  | .owner => 12
  | .arenaView => 13
  | .nominal => 14

theorem flatTag_code_injective : ∀ {a b : FlatTag}, a.code = b.code → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [FlatTag.code] at h ⊢

/-- 64-bit NaN-boxed Engine value (`<= 8` bytes). -/
inductive FlatVal where
  | unboxedFloat (bits : UInt64) (nonNanTag : bits.toNat / (2^50) ≠ 16383)
  | tagged (tag : FlatTag) (payload : Nat)
  deriving Repr

namespace FlatVal

def unit : FlatVal := .tagged .unit 0
def bool (b : Bool) : FlatVal := .tagged .bool (if b then 1 else 0)
def int32 (n : Int) : FlatVal := .tagged .int n.toNat
def reuseNull : FlatVal := .tagged .reuseNull 0
def ptr (p : Nat) : FlatVal := .tagged .ptr p
def owner (oid : Nat) : FlatVal := .tagged .owner oid
def staticClosure (codeIdx : Nat) : FlatVal := .tagged .staticClosure codeIdx
def nominal (tagId : Nat) : FlatVal := .tagged .nominal tagId
def arenaView (viewIdx : Nat) : FlatVal := .tagged .arenaView viewIdx

/-- Abstract bit-word injection for `tagged` values showing tag+payload separation. -/
def taggedWord (tag : FlatTag) (payload : Nat) : Nat :=
  (tag.code * (2 ^ 46)) + (payload % (2 ^ 46))

theorem taggedWord_tag_inj {t₁ t₂ : FlatTag} {p₁ p₂ : Nat}
    (h1 : p₁ < 2 ^ 46) (h2 : p₂ < 2 ^ 46)
    (heq : taggedWord t₁ p₁ = taggedWord t₂ p₂) : t₁ = t₂ ∧ p₁ = p₂ := by
  simp only [taggedWord, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  have hd : t₁.code = t₂.code := by omega
  have htag := flatTag_code_injective hd
  rw [hd] at heq
  exact ⟨htag, by omega⟩

end FlatVal

/-- Compact heap object header kinds matching `vm/core/src/flat/layout.rs`. -/
inductive ObjKind where
  | i64
  | u64
  | boxedF64
  | tagged
  | record
  | closure
  | aggregate
  | reuseToken
  | cold
  | free
  | flatList
  deriving DecidableEq, Repr, BEq

/-- The header an item of a flat list would have as an object of its own, with
its count of fields. A flat list has it once, for all of its items. -/
inductive ItemHeader where
  | tagged (tagId ordCount arity : Nat)
  | record (shapeId arity : Nat)
  deriving DecidableEq, Repr

/-- How a C struct appears as a Flick value (Rust `CKind`), with its tag or
shape interned. A tagged-record struct is the record inside a tagged wrapper. -/
inductive CKind where
  | tagged (tagId : Nat)
  | taggedRecord (shapeId : Nat)
  | record (shapeId : Nat)
  deriving DecidableEq, Repr

mutual
  /-- A C field type: a scalar `CField`, or a nested struct stored inline. -/
  inductive CTy where
    | scalar (f : CField)
    | nested (layout : CLay)

  /-- A C layout resolved for the Engine heap (Rust `CLayout`): fields in
  value order, each at its byte offset, nested layouts resolved. -/
  structure CLay where
    kind : CKind
    size : Nat
    fields : List (Nat × CTy)
end

deriving instance Repr for CTy, CLay

/-- Inline / cold payload stored at a flat word slot `p`. A `cStruct` is a
plain-data C struct (Rust `CStructData`): its C bytes, and per field the owned
heap object of a field a register cannot hold unboxed, else `unit`. A
`flatList` keeps the fields of its `len` items side by side in `words` (Rust
`OBJ_FLAT_LIST`). -/
inductive FlatPayload where
  | i64 (v : Int)
  | u64 (v : Nat)
  | boxedF64 (bits : UInt64)
  | tagged (tagId : Nat) (ordCount : Nat) (fields : List FlatVal) (layout : Option CellLayout)
  | record (shapeId : Nat) (fields : List FlatVal)
  | closure (code : CodeId) (captures : List FlatVal)
  | aggregate (tagId : Nat) (ordCount : Nat) (fields : List FlatVal)
  | reuseToken (kind : ReuseKind) (cap : Nat) (layout : Option CellLayout)
  | cold (obj : HeapObj)
  | cStruct (layout : CLay) (bytes : List UInt8) (boxed : List FlatVal)
  | flatList (header : ItemHeader) (len : Nat) (words : List FlatVal)
  deriving Repr

/-- Flat heap slot holding a compact 2-word-equivalent header (`kind`, `rc`) and payload. -/
structure FlatSlot where
  kind : ObjKind
  rc : Nat
  payload : FlatPayload
  deriving Repr

/-- Interned tables (`TagId`, `FieldId`, `ShapeId`) owned by prepared bytecode / VM. -/
structure InternEnv where
  shapeFields : Nat → Option (List Nat)
  deriving Inhabited

/-- Flat Engine heap tracking live word slots, `FlatVal` allocations, and string alloc counter. -/
structure FlatHeap where
  nextPtr : Nat
  slots : List (Nat × FlatSlot)
  stringAllocs : Nat
  deriving Repr

def FlatHeap.empty : FlatHeap := ⟨1, [], 0⟩

def FlatHeap.get (h : FlatHeap) (p : Nat) : Option FlatSlot :=
  (h.slots.find? fun e => e.1 == p).map Prod.snd

def FlatHeap.set (h : FlatHeap) (p : Nat) (s : FlatSlot) : FlatHeap :=
  { h with slots := (p, s) :: h.slots.filter (fun e => e.1 != p) }

def FlatHeap.remove (h : FlatHeap) (p : Nat) : FlatHeap :=
  { h with slots := h.slots.filter (fun e => e.1 != p) }

def FlatHeap.alloc (h : FlatHeap) (kind : ObjKind) (payload : FlatPayload) : FlatHeap × FlatVal :=
  let p := h.nextPtr
  ({ h with nextPtr := p + 1, slots := (p, ⟨kind, 1, payload⟩) :: h.slots }, FlatVal.ptr p)

def FlatHeap.incRc (h : FlatHeap) (p : Nat) : FlatHeap :=
  match h.get p with
  | none => h
  | some s => h.set p { s with rc := s.rc + 1 }

def FlatHeap.dupVal (h : FlatHeap) : FlatVal → FlatHeap
  | .tagged .ptr p => h.incRc p
  | _ => h

theorem flatDup_zero_string_allocs (h : FlatHeap) (fv : FlatVal) :
    (h.dupVal fv).stringAllocs = h.stringAllocs := by
  cases fv with
  | unboxedFloat _ _ => rfl
  | tagged t p =>
      cases t <;> simp only [FlatHeap.dupVal] <;> try rfl
      dsimp [FlatHeap.incRc]
      cases h.get p <;> rfl

/-- Child `FlatVal`s released when a `FlatSlot` drops to `rc = 0`. -/
def FlatPayload.children : FlatPayload → List FlatVal
  | .tagged _ _ fs _ => fs
  | .record _ fs => fs
  | .closure _ cs => cs
  | .aggregate _ _ fs => fs
  | .cStruct _ _ boxed => boxed
  | .flatList _ _ words => words
  | _ => []

def FlatHeap.dropVal (fuel : Nat) (h : FlatHeap) : FlatVal → FlatHeap
  | .tagged .ptr p =>
      match fuel with
      | 0 => h
      | f + 1 =>
          match h.get p with
          | none => h
          | some s =>
              if s.rc ≤ 1 then
                let h' := h.remove p
                s.payload.children.foldl (fun acc c => acc.dropVal f c) h'
              else
                h.set p { s with rc := s.rc - 1 }
  | _ => h

def FlatHeap.dropVals (fuel : Nat) (h : FlatHeap) (vs : List FlatVal) : FlatHeap :=
  vs.foldl (fun acc v => acc.dropVal fuel v) h

/-- Construct tagged object using pre-interned `tagId` with zero string allocations. -/
def FlatHeap.constructTagged (h : FlatHeap) (tagId ordCount : Nat) (fields : List FlatVal)
    (layout : Option CellLayout) : FlatHeap × FlatVal :=
  h.alloc .tagged (.tagged tagId ordCount fields layout)

/-- Fast tag & arity match on inline header (`TagId`, `ordCount`, `fields.length`), zero string allocs. -/
def FlatHeap.matchTaggedFast (h : FlatHeap) (v : FlatVal) (expectedTag expectedArity : Nat) :
    FlatHeap × Bool :=
  match v with
  | .tagged .ptr p =>
      match h.get p with
      | some ⟨.tagged, _, .tagged tid _ fs _⟩ => (h, tid == expectedTag && fs.length == expectedArity)
      | _ => (h, false)
  | _ => (h, false)

/-- Construct shape-slotted record (`ShapeId` + ordered slots) with zero string allocations. -/
def FlatHeap.allocRecordShaped (h : FlatHeap) (shapeId : Nat) (fields : List FlatVal) :
    FlatHeap × FlatVal :=
  h.alloc .record (.record shapeId fields)

/-- Indexed record slot read (`FieldSlot`), zero string allocations. -/
def FlatHeap.fieldSlot (h : FlatHeap) (env : InternEnv) (v : FlatVal) (fid slot : Nat) :
    FlatHeap × Option FlatVal :=
  match v with
  | .tagged .ptr p =>
      match h.get p with
      | some ⟨.record, _, .record sid fs⟩ =>
          match env.shapeFields sid with
          | some fids =>
              if fids[slot]? == some fid then
                match fs[slot]? with
                | some fv => (h.dupVal fv, some fv)
                | none => (h, none)
              else (h, none)
          | none => (h, none)
      | _ => (h, none)
  | _ => (h, none)

/-- Interned record field lookup (`FieldId`), zero string allocations. -/
def FlatHeap.fieldById (h : FlatHeap) (env : InternEnv) (v : FlatVal) (fid : Nat) :
    FlatHeap × Option FlatVal :=
  match v with
  | .tagged .ptr p =>
      match h.get p with
      | some ⟨.record, _, .record sid fs⟩ =>
          match env.shapeFields sid with
          | some fids =>
              match fids.findIdx? (fun x => x == fid) with
              | some idx =>
                  match fs[idx]? with
                  | some fv => (h.dupVal fv, some fv)
                  | none => (h, none)
              | none => (h, none)
          | none => (h, none)
      | _ => (h, none)
  | _ => (h, none)

theorem flatConstruct_zero_string_allocs (h : FlatHeap) (tagId ordCount : Nat)
    (fields : List FlatVal) (layout : Option CellLayout) :
    (h.constructTagged tagId ordCount fields layout).1.stringAllocs = h.stringAllocs := rfl

theorem flatMatch_zero_string_allocs (h : FlatHeap) (v : FlatVal) (tagId arity : Nat) :
    (h.matchTaggedFast v tagId arity).1.stringAllocs = h.stringAllocs := by
  cases v with
  | unboxedFloat _ _ => rfl
  | tagged t p =>
      cases t <;> simp [FlatHeap.matchTaggedFast]
      cases hget : h.get p with
      | none => rfl
      | some s =>
          cases s with
          | mk k rc pl =>
              cases k <;> cases pl <;> simp

theorem flatField_zero_string_allocs (h : FlatHeap) (env : InternEnv) (v : FlatVal) (fid : Nat) :
    (h.fieldById env v fid).1.stringAllocs = h.stringAllocs := by
  cases v with
  | unboxedFloat _ _ => rfl
  | tagged t p =>
      cases t <;> simp only [FlatHeap.fieldById] <;> try rfl
      cases hget : h.get p with
      | none => rfl
      | some s =>
          cases s with
          | mk k rc pl =>
              cases k <;> cases pl <;> simp <;> try rfl
              rename_i sid fs
              cases env.shapeFields sid with
              | none => rfl
              | some fids =>
                  dsimp only
                  cases fids.findIdx? (fun x => x == fid) with
                  | none => rfl
                  | some idx =>
                      dsimp only
                      cases fs[idx]? with
                      | none => rfl
                      | some fv => exact flatDup_zero_string_allocs h fv

theorem flatFieldSlot_zero_string_allocs (h : FlatHeap) (env : InternEnv) (v : FlatVal)
    (fid slot : Nat) :
    (h.fieldSlot env v fid slot).1.stringAllocs = h.stringAllocs := by
  cases v with
  | unboxedFloat _ _ => rfl
  | tagged t p =>
      cases t <;> simp only [FlatHeap.fieldSlot] <;> try rfl
      cases hget : h.get p with
      | none => rfl
      | some s =>
          cases s with
          | mk k rc pl =>
              cases k <;> cases pl <;> simp <;> try rfl
              rename_i sid fs
              cases env.shapeFields sid with
              | none => rfl
              | some fids =>
                  dsimp only
                  split
                  · cases fs[slot]? with
                    | none => rfl
                    | some fv => exact flatDup_zero_string_allocs h fv
                  · rfl

end Flick.FlatHeap
