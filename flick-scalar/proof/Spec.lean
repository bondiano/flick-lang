import Formal.NumericPolicy

/-!
# The words of `flick-scalar`

The value word and the header words of the Engine's flat heap as arithmetic on
natural numbers, and the facts that make the value encoding reversible. `Int`
arithmetic needs no definition here: it is stated with `Flick.FixedWidth`, the
numeric policy of `formal/` (imported, not restated).
-/

namespace Spec

/-- `n` fits an `i32`. -/
def IsI32 (n : Int) : Prop := -2147483648 ≤ n ∧ n < 2147483648

/-! ## The value word

A word whose top 14 bits are all 1 is a tagged value: bits 46..50 hold the tag
and bits 0..46 the payload. -/

def two32 : Nat := 4294967296
def two42 : Nat := 4398046511104
def two46 : Nat := 70368744177664
def two64 : Nat := 18446744073709551616

/-- The top 14 bits of a word: `0xFFFC_0000_0000_0000`. -/
def tagMask : Nat := 18445618173802708992

/-- The word of tag `t` (taken modulo 16) and payload `p` (modulo 2^46). -/
def tagged (t p : Nat) : Nat := tagMask + t % 16 * two46 + p % two46

def isTagged (w : Nat) : Bool := decide (tagMask ≤ w)
def tagOf (w : Nat) : Nat := w / two46 % 16
def payloadOf (w : Nat) : Nat := w % two46
def payload32Of (w : Nat) : Nat := w % two32
def subtagOf (w : Nat) : Nat := w / two32 % 16384

/-- A nominal value: inner tag `i` (bits 42..46), interned tag id `id` (bits
32..42) and payload `p` (bits 0..32). -/
def nominal (i id p : Nat) : Nat := tagged 8 (i % 16 * two42 + id % 1024 * two32 + p % two32)

def nominalInnerOf (w : Nat) : Nat := w / two42 % 16
def nominalIdOf (w : Nat) : Nat := w / two32 % 1024

/-- The two's complement bits of an `Int`. -/
def intBits (v : Int) : Nat := (v % 4294967296).toNat

/-- The encoding is reversible: a tagged word gives back its tag and payload,
a nominal word its parts, and an `Int` payload its value under the numeric
policy. Every word stays below 2^64. -/
def Reversible : Prop :=
  (∀ t p, tagged t p < two64 ∧ isTagged (tagged t p) = true ∧
    tagOf (tagged t p) = t % 16 ∧ payloadOf (tagged t p) = p % two46) ∧
  (∀ i id p, tagOf (nominal i id p) = 8 ∧ nominalInnerOf (nominal i id p) = i % 16 ∧
    nominalIdOf (nominal i id p) = id % 1024 ∧ payload32Of (nominal i id p) = p % two32) ∧
  (∀ v, IsI32 v → Flick.FixedWidth.wrap 32 true (payload32Of (tagged 2 (intBits v))) = v) ∧
  (∀ w, w < two64 → isTagged w = false → w < tagMask)

/-! ## The header words of an object -/

/-- The first word: the kind (bits 0..8), the flags (8..16), the count of slots
(16..32) and the reference count (32..64). -/
def word0 (kind flags slots rc : Nat) : Nat :=
  kind + flags * 256 + slots * 65536 + rc * two32

/-- The second word: the tag, length or offset (bits 0..32), the code of the
block's size (32..48) and a number that depends on the kind (48..64). -/
def word1 (aux code info : Nat) : Nat :=
  aux + code * two32 + info * 281474976710656

/-! ## The sizes of blocks -/

/-- Whether blocks have the size `c`: each number from 2 to 16, then the powers
of two and the numbers halfway between them. -/
def IsBlockSize (c : Nat) : Prop :=
  (2 ≤ c ∧ c ≤ 16) ∨ (∃ k, 4 ≤ k ∧ c = 2 ^ (k + 1)) ∨ (∃ k, 4 ≤ k ∧ c = 3 * 2 ^ (k - 1))

end Spec
