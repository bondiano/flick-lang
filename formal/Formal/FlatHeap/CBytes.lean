import Formal.MemoryMachine.Syntax

/-!
# C Struct Bytes (`Formal.FlatHeap.CBytes`)

The byte encoding of plain-data `@c "struct"` fields that the Engine heap
stores (`vm/core/src/flat/c_struct.rs`): little-endian naturals, two's
complement integers, per-`CField` scalar encode/decode with their round trips,
and byte placement (`writeAt`/`readAt`). Writes to disjoint ranges commute
with reads, which is what keeps a nested struct's bytes intact inline at its
offset and makes field-wise equality ignore padding.
-/

namespace Flick.FlatHeap

/-- The `w` little-endian bytes of `n mod 2^(8w)`. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, n => UInt8.ofNat n :: leBytes w (n / 256)

/-- The natural a little-endian byte list denotes. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

theorem leBytes_length (w n : Nat) : (leBytes w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [leBytes, ih]

theorem leNat_leBytes (w n : Nat) : leNat (leBytes w n) = n % 2 ^ (8 * w) := by
  induction w generalizing n with
  | zero => simp [leBytes, leNat, Nat.mod_one]
  | succ w ih =>
      have h : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      simp only [leBytes, leNat, ih, UInt8.toNat_ofNat', h, Nat.mod_mul]

/-- The `w`-byte two's complement bit pattern of `i`. -/
def twos (w : Nat) (i : Int) : Nat := (i % (2 ^ (8 * w) : Nat)).toNat

/-- Two's complement encoding of `i` in `w` bytes. -/
def encodeInt (w : Nat) (i : Int) : List UInt8 := leBytes w (twos w i)

/-- Reads `bs` as a `w`-byte two's complement integer. -/
def decodeInt (w : Nat) (bs : List UInt8) : Int :=
  if leNat bs < 2 ^ (8 * w - 1) then leNat bs else (leNat bs : Int) - (2 ^ (8 * w) : Nat)

theorem decodeInt_encodeInt {w : Nat} {i : Int} (hw : 0 < w)
    (hlo : -((2 ^ (8 * w - 1) : Nat) : Int) ≤ i) (hhi : i < ((2 ^ (8 * w - 1) : Nat) : Int)) :
    decodeInt w (encodeInt w i) = i := by
  have hN : 2 ^ (8 * w) = 2 * 2 ^ (8 * w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  simp only [decodeInt, encodeInt, leNat_leBytes, twos]
  generalize 2 ^ (8 * w - 1) = K at *
  generalize 2 ^ (8 * w) = N at *
  subst hN
  have hmod : i % ((2 * K : Nat) : Int) = if 0 ≤ i then i else i + (2 * K : Nat) := by
    split
    · exact Int.emod_eq_of_lt (by assumption) (by omega)
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega

/-- The `w` bytes of `bs` from offset `off`. -/
def readAt (bs : List UInt8) (off w : Nat) : List UInt8 := (bs.drop off).take w

/-- `bs` with the bytes from offset `off` replaced by `v`. -/
def writeAt (bs : List UInt8) (off : Nat) (v : List UInt8) : List UInt8 :=
  bs.take off ++ v ++ bs.drop (off + v.length)

private theorem getElem?_readAt (bs : List UInt8) (off w k : Nat) :
    (readAt bs off w)[k]? = if k < w then bs[off + k]? else none := by
  simp only [readAt, List.getElem?_take, List.getElem?_drop]

private theorem getElem?_writeAt {bs v : List UInt8} {off : Nat} (h : off ≤ bs.length)
    (j : Nat) :
    (writeAt bs off v)[j]? =
      if j < off then bs[j]? else if j < off + v.length then v[j - off]? else bs[j]? := by
  have ht : (bs.take off).length = off := by simp [h]
  simp only [writeAt, List.append_assoc]
  split
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp [*]
  · rw [List.getElem?_append_right (by omega), ht]
    split
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega

theorem writeAt_length {bs v : List UInt8} {off : Nat} (h : off + v.length ≤ bs.length) :
    (writeAt bs off v).length = bs.length := by
  simp [writeAt]; omega

/-- Reading the range just written gives back the written bytes. -/
theorem readAt_writeAt_self {bs v : List UInt8} {off : Nat} (h : off + v.length ≤ bs.length) :
    readAt (writeAt bs off v) off v.length = v := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_readAt]
  split
  · rw [getElem?_writeAt (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · exact (List.getElem?_eq_none (by omega)).symm

/-- A write leaves every byte range it does not overlap unchanged. -/
theorem readAt_writeAt_disjoint {bs v : List UInt8} {off off' w : Nat}
    (h : off + v.length ≤ bs.length) (hd : off' + w ≤ off ∨ off + v.length ≤ off') :
    readAt (writeAt bs off v) off' w = readAt bs off' w := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_readAt, getElem?_readAt]
  split
  · rw [getElem?_writeAt (by omega)]
    split
    · rfl
    · rw [ite_eq_right (by omega)]
  · rfl

end Flick.FlatHeap

namespace Flick.MemoryMachine.CField

open Flick.FlatHeap

/-- A scalar C field value: a boolean, a signed integer, or the natural an
unsigned integer denotes or a float's IEEE bit pattern. -/
inductive Scalar where
  | bool (b : Bool)
  | int (i : Int)
  | nat (n : Nat)
  deriving DecidableEq, Repr

/-- Bytes of a field kind; a nested struct's size comes from its layout. -/
def width : CField → Nat
  | .bool | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .int64 | .uint64 | .float64 => 8
  | .struct _ => 0

/-- Little-endian bytes of a scalar: `Bool` as `0`/`1`, signed kinds in two's
complement, unsigned kinds and float bit patterns as naturals. -/
def encode (f : CField) : Scalar → List UInt8
  | .bool b => leBytes f.width (if b then 1 else 0)
  | .int i => encodeInt f.width i
  | .nat n => leBytes f.width n

/-- Reads a scalar back; a `Bool` is any nonzero byte. -/
def decode (f : CField) (bs : List UInt8) : Scalar :=
  match f with
  | .bool => .bool (leNat bs != 0)
  | .int8 | .int16 | .int32 | .int64 => .int (decodeInt f.width bs)
  | _ => .nat (leNat bs)

/-- The values a field kind holds: signed kinds in their two's complement
range, unsigned kinds and float bit patterns below `2^(8·width)`. -/
def InRange (f : CField) : Scalar → Prop
  | .bool _ => f = .bool
  | .int i => (f = .int8 ∨ f = .int16 ∨ f = .int32 ∨ f = .int64) ∧
      -((2 ^ (8 * f.width - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (8 * f.width - 1) : Nat) : Int)
  | .nat n => (f = .uint8 ∨ f = .uint16 ∨ f = .uint32 ∨ f = .uint64 ∨ f = .float32 ∨
      f = .float64) ∧ n < 2 ^ (8 * f.width)

theorem encode_length (f : CField) (v : Scalar) : (f.encode v).length = f.width := by
  cases v <;> simp [encode, encodeInt, leBytes_length]

/-- Every scalar kind decodes what it encodes, for a value in its range. -/
theorem decode_encode {f : CField} {v : Scalar} (h : f.InRange v) :
    f.decode (f.encode v) = v := by
  cases v with
  | bool b =>
      cases (show f = .bool from h)
      cases b <;> rfl
  | int i =>
      obtain ⟨hf, hlo, hhi⟩ := h
      have hw : 0 < f.width := by rcases hf with rfl | rfl | rfl | rfl <;> decide
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp only [decode, encode, decodeInt_encodeInt hw hlo hhi]
  | nat n =>
      obtain ⟨hf, hn⟩ := h
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [decode, encode, leNat_leBytes, Nat.mod_eq_of_lt hn]

end Flick.MemoryMachine.CField
