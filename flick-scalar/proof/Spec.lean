prelude
import Trusted.MirSemantics
import Formal.NumericPolicy

/-!
# What `flick-scalar` computes

Each function of the crate is named by its path and specified over every
argument its Rust type admits: it returns the stated value, without faulting
or diverging. `Int` arithmetic is stated with `Flick.FixedWidth`, the numeric
policy of `formal/` (imported, not restated). The value encoding is stated as
arithmetic on the 64-bit word, and the facts that make it a reversible
encoding are part of the property.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-! ## Calls -/

/-- The crate function `name` returns `out` when called on `args`, without
faulting or diverging. -/
def Returns (p : Program) (name : String) (args : List Val) (out : Val) : Prop :=
  ∃ defId body, Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = name ∧
    SatisfiesPost (entryProgForBody p defId) { args := args }
      (fun o => o = .returned ⟨out, ⟨[]⟩⟩) ∧
    ¬ Diverges (entryProgForBody p defId) { args := args }

/-- The `u64` of value `n`. -/
def u64 (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- The `u32` of value `n`. -/
def u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- The `i32` of value `n`, held as its two's complement bits. -/
def i32 (n : Int) : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 (n % 4294967296).toNat⟩

/-- `n` fits an `i32`. -/
def IsI32 (n : Int) : Prop := -2147483648 ≤ n ∧ n < 2147483648

/-! ## `Int` arithmetic -/

/-- `name` computes `f` on every two `Int`s, its result wrapped as an `Int`. -/
def IntOp (p : Program) (name : String) (f : Int → Int → Int) : Prop :=
  ∀ a b : Int, IsI32 a → IsI32 b → Returns p name [i32 a, i32 b] (i32 (f a b))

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

/-! ## The value functions -/

def Word1 (p : Program) (name : String) (f : Nat → Val) : Prop :=
  ∀ w, w < two64 → Returns p name [u64 w] (f w)

def Values (p : Program) : Prop :=
  Word1 p "rust-path-v1::value::is_tagged_bits" (fun w => .bool (isTagged w)) ∧
  Word1 p "rust-path-v1::value::is_f64_bits" (fun w => .bool (!isTagged w)) ∧
  Word1 p "rust-path-v1::value::tag_of_bits" (fun w => u64 (tagOf w)) ∧
  Word1 p "rust-path-v1::value::payload_of_bits" (fun w => u64 (payloadOf w)) ∧
  Word1 p "rust-path-v1::value::payload32_of_bits" (fun w => u32 (payload32Of w)) ∧
  Word1 p "rust-path-v1::value::subtag_of_bits" (fun w => u32 (subtagOf w)) ∧
  (∀ t q, t < two64 → q < two64 →
    Returns p "rust-path-v1::value::make_tagged_bits" [u64 t, u64 q] (u64 (tagged t q))) ∧
  Returns p "rust-path-v1::value::val_unit" [] (u64 (tagged 0 0)) ∧
  Returns p "rust-path-v1::value::val_initializing" [] (u64 (tagged 14 0)) ∧
  Returns p "rust-path-v1::value::val_uninit" [] (u64 (tagged 15 0)) ∧
  Returns p "rust-path-v1::value::val_reuse_null" [] (u64 (tagged 6 0)) ∧
  (∀ b, Returns p "rust-path-v1::value::val_bool" [.bool b]
    (u64 (tagged 1 (if b then 1 else 0)))) ∧
  (∀ v, IsI32 v → Returns p "rust-path-v1::value::val_int" [i32 v] (u64 (tagged 2 (intBits v)))) ∧
  (∀ o, o < two32 → Returns p "rust-path-v1::value::val_ptr" [u32 o] (u64 (tagged 3 o))) ∧
  (∀ i, i < two32 →
    Returns p "rust-path-v1::value::val_external_cell" [u32 i] (u64 (tagged 5 i))) ∧
  (∀ code tid, code < two32 → tid < two32 →
    Returns p "rust-path-v1::value::val_static_closure" [u32 code, u32 tid]
      (u64 (tagged 4 (tid % 16384 * two32 + code)))) ∧
  (∀ sub bits, sub < 16384 → bits < two32 →
    Returns p "rust-path-v1::value::val_small_num" [u32 sub, u32 bits]
      (u64 (tagged 7 (sub * two32 + bits)))) ∧
  (∀ i id q, i < two64 → id < two32 → q < two32 →
    Returns p "rust-path-v1::value::val_nominal" [u64 i, u32 id, u32 q] (u64 (nominal i id q))) ∧
  Word1 p "rust-path-v1::value::is_tagged" (fun w => .bool (isTagged w)) ∧
  Word1 p "rust-path-v1::value::val_tag" (fun w => u64 (tagOf w)) ∧
  Word1 p "rust-path-v1::value::val_payload32" (fun w => u32 (payload32Of w)) ∧
  Word1 p "rust-path-v1::value::nominal_inner_tag" (fun w => u64 (nominalInnerOf w)) ∧
  Word1 p "rust-path-v1::value::nominal_tag_id" (fun w => u32 (nominalIdOf w))

/-! ## The crate -/

def property (p : Program) : Prop :=
  IntOp p "rust-path-v1::numeric::int_add" (fun a b => Flick.FixedWidth.wrap 32 true (a + b)) ∧
  IntOp p "rust-path-v1::numeric::int_sub" (fun a b => Flick.FixedWidth.wrap 32 true (a - b)) ∧
  IntOp p "rust-path-v1::numeric::int_mul" (fun a b => Flick.FixedWidth.wrap 32 true (a * b)) ∧
  IntOp p "rust-path-v1::numeric::int_div" (Flick.FixedWidth.safeDiv 32 true) ∧
  IntOp p "rust-path-v1::numeric::int_rem" (Flick.FixedWidth.safeRem 32 true) ∧
  Values p ∧ Reversible

def specs : Specs := ⟨fun _ _ => True, property⟩

end Spec
