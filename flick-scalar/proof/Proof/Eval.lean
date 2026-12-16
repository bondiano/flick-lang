prelude
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas
import Anneal.MirSymExec.SymTree
import Anneal.MirWp.Scalars
import Anneal.InitLemmas

/-! Symbolic scalar expressions over `u64` and `u32` values, evaluated to naturals. -/

namespace Proof.Eval

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.InitLemmas

/-- The `u64` scalar of value `n`. -/
abbrev u64 (n : Nat) : ScalarVal := ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- The `u32` scalar of value `n`. -/
abbrev u32 (n : Nat) : ScalarVal := ⟨.i32, false, BitVec.ofNat 128 n⟩

theorem mod64 : intWidthModulus .i64 = 2 ^ 64 := rfl
theorem mod32 : intWidthModulus .i32 = 2 ^ 32 := rfl
theorem half32 : intWidthHalfModulus .i32 = 2 ^ 31 := rfl

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide))

theorem trunc64 {n : Nat} (h : n < 2 ^ 64) :
    truncateBits .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [toNat_ofNat h, mod64]; exact h)

theorem trunc32 {n : Nat} (h : n < 2 ^ 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [toNat_ofNat (Nat.lt_trans h (by decide)), mod32]; exact h)

/-! ## Composition -/

theorem eval_lit64 (env : SymEnv) {n : Nat} (h : n < 2 ^ 64) :
    (SymScalar.lit (u64 n)).eval env = u64 n := by
  show (⟨.i64, false, truncateBitsComp .i64 (BitVec.ofNat 128 n)⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc64 h]

theorem eval_lit32 (env : SymEnv) (s : Bool) {n : Nat} (h : n < 2 ^ 32) :
    (SymScalar.lit ⟨.i32, s, BitVec.ofNat 128 n⟩).eval env = ⟨.i32, s, BitVec.ofNat 128 n⟩ := by
  show (⟨.i32, s, truncateBitsComp .i32 (BitVec.ofNat 128 n)⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc32 h]

theorem eval_var64 {env : SymEnv} {i n : Nat} (he : env i = .scalar (u64 n)) (h : n < 2 ^ 64) :
    (SymScalar.var i .i64 false).eval env = u64 n := by
  show (match env i with
    | .scalar sv => (⟨.i64, false, truncateBitsComp .i64 sv.bits⟩ : ScalarVal)
    | _ => ⟨.i64, false, BitVec.ofNat 128 0⟩) = _
  rw [he]
  show (⟨.i64, false, truncateBitsComp .i64 (BitVec.ofNat 128 n)⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc64 h]

theorem eval_var32 {env : SymEnv} {i n : Nat} (he : env i = .scalar (u32 n)) (h : n < 2 ^ 32) :
    (SymScalar.var i .i32 false).eval env = u32 n := by
  show (match env i with
    | .scalar sv => (⟨.i32, false, truncateBitsComp .i32 sv.bits⟩ : ScalarVal)
    | _ => ⟨.i32, false, BitVec.ofNat 128 0⟩) = _
  rw [he]
  show (⟨.i32, false, truncateBitsComp .i32 (BitVec.ofNat 128 n)⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc32 h]

theorem eval_binOp {env : SymEnv} {op : BinOp} {l r : SymScalar} {x y z : ScalarVal}
    (hl : l.eval env = x) (hr : r.eval env = y)
    (h : evalBinOpComp op (.scalar x) (.scalar y) = .ok (.scalar z)) :
    (SymScalar.binOp op l r).eval env = z := by
  rw [SymScalar.eval, hl, hr, h]

theorem eval_shift {env : SymEnv} {op : BinOp} {l r : SymScalar} {x y z : ScalarVal}
    (hl : l.eval env = x) (hr : r.eval env = y)
    (h : evalBinOpComp op (.scalar x) (.scalar y) = .ok (.scalar z)) :
    (SymScalar.shift op l r).eval env = z := by
  rw [SymScalar.eval, hl, hr, h]

theorem eval_cast {env : SymEnv} {w : IntWidth} {s : Bool} {src : SymScalar} {x z : ScalarVal}
    (hs : src.eval env = x) (h : evalIntToIntCastComp (.scalar x) (.int w s) = .ok (.scalar z)) :
    (SymScalar.cast w s src).eval env = z := by
  rw [SymScalar.eval, hs, h]

/-! ## Operations -/

theorem op_and {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalBinOpComp .bitAnd (.scalar (u64 x)) (.scalar (u64 y)) = .ok (.scalar (u64 (x &&& y))) := by
  have hxy : x &&& y < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left hx
  rw [evalBinOpComp_eq, evalBinOp_bitAnd_eq .i64 false _ _
    (by rw [toNat_ofNat hx, mod64]; exact hx) (by rw [toNat_ofNat hy, mod64]; exact hy),
    toNat_ofNat hx, toNat_ofNat hy]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.i64, false, b⟩)) (trunc64 hxy)

theorem op_or {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalBinOpComp .bitOr (.scalar (u64 x)) (.scalar (u64 y)) = .ok (.scalar (u64 (x ||| y))) := by
  have hxy : x ||| y < 2 ^ 64 := Nat.or_lt_two_pow hx hy
  rw [evalBinOpComp_eq, evalBinOp_bitOr_eq .i64 false _ _
    (by rw [toNat_ofNat hx, mod64]; exact hx) (by rw [toNat_ofNat hy, mod64]; exact hy),
    toNat_ofNat hx, toNat_ofNat hy]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.i64, false, b⟩)) (trunc64 hxy)

theorem op_shl {x k : Nat} (s : Bool) (hx : x < 2 ^ 64) (hk : k < 64) :
    evalBinOpComp .shl (.scalar (u64 x)) (.scalar ⟨.i32, s, BitVec.ofNat 128 k⟩) =
      .ok (.scalar (u64 (x * 2 ^ k % 2 ^ 64))) := by
  have hk' : (BitVec.ofNat 128 k).toNat = k := toNat_ofNat (by omega)
  have hm : Nat.mod k (IntWidth.bitWidth .i64) = k := Nat.mod_eq_of_lt hk
  have e : Nat.mod (Nat.shiftLeft x k) (intWidthModulus .i64) = x * 2 ^ k % 2 ^ 64 := by
    rw [mod64]; exact congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq x k)
  rw [evalBinOpComp_eq]
  cases s
  · rw [evalBinOp_shl_unsigned_eq .i64 .i32 (by rw [toNat_ofNat hx, mod64]; exact hx)
      (by rw [hk', mod32]; omega), toNat_ofNat hx, hk', hm, e]
  · rw [evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 (by rw [toNat_ofNat hx, mod64]; exact hx)
      (by rw [hk', half32]; omega), toNat_ofNat hx, hk', hm, e]

theorem op_shr {x k : Nat} (s : Bool) (hx : x < 2 ^ 64) (hk : k < 64) :
    evalBinOpComp .shr (.scalar (u64 x)) (.scalar ⟨.i32, s, BitVec.ofNat 128 k⟩) =
      .ok (.scalar (u64 (x / 2 ^ k))) := by
  have hk' : (BitVec.ofNat 128 k).toNat = k := toNat_ofNat (by omega)
  have hm : Nat.mod k (IntWidth.bitWidth .i64) = k := Nat.mod_eq_of_lt hk
  have e : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
  rw [evalBinOpComp_eq]
  cases s
  · rw [evalBinOp_shr_unsigned_eq .i64 .i32 (by rw [toNat_ofNat hx, mod64]; exact hx)
      (by rw [hk', mod32]; omega), toNat_ofNat hx, hk', hm, e]
  · rw [evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 (by rw [toNat_ofNat hx, mod64]; exact hx)
      (by rw [hk', half32]; omega), toNat_ofNat hx, hk', hm, e]

/-- `u64 as u32` keeps the low 32 bits. -/
theorem cast_64_32 {x : Nat} (hx : x < 2 ^ 64) :
    evalIntToIntCastComp (.scalar (u64 x)) (.int .i32 false) = .ok (.scalar (u32 (x % 2 ^ 32))) := by
  have e : Nat.mod x (2 ^ 64) = x := Nat.mod_eq_of_lt hx
  rw [evalIntToIntCastComp_eq, evalIntToIntCast_unsigned, toNat_ofNat hx, mod64, mod32, e]
  rfl

/-- `u32 as u64` keeps the value. -/
theorem cast_32_64 {x : Nat} (hx : x < 2 ^ 32) :
    evalIntToIntCastComp (.scalar (u32 x)) (.int .i64 false) = .ok (.scalar (u64 x)) := by
  have e1 : Nat.mod x (2 ^ 32) = x := Nat.mod_eq_of_lt hx
  have e2 : Nat.mod x (2 ^ 64) = x := Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  rw [evalIntToIntCastComp_eq, evalIntToIntCast_unsigned,
    toNat_ofNat (Nat.lt_trans hx (by decide)), mod64, mod32, e1, e2]

theorem int_beq (x y : Nat) : (Int.ofNat x == Int.ofNat y) = (x == y) := by
  cases h : x == y
  · cases h' : (Int.ofNat x == Int.ofNat y)
    · rfl
    · exact absurd (Int.ofNat.inj (eq_of_beq h')) (Nat.ne_of_beq_eq_false h)
  · rw [Nat.eq_of_beq_eq_true h]; exact beq_self_eq_true _

/-- `==` on `u64` values. -/
theorem op_eq64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalBinOpComp .eq (.scalar (u64 x)) (.scalar (u64 y)) = .ok (.bool (x == y)) := by
  rw [evalBinOpComp_eq, (evalBinOp_cmp_eq .i64 false _ _).1,
    decodeScalar_unsigned_of_lt (by rw [toNat_ofNat hx, mod64]; exact hx),
    decodeScalar_unsigned_of_lt (by rw [toNat_ofNat hy, mod64]; exact hy),
    toNat_ofNat hx, toNat_ofNat hy, int_beq]

/-- `!=` on `u64` values. -/
theorem op_ne64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalBinOpComp .ne (.scalar (u64 x)) (.scalar (u64 y)) = .ok (.bool (x != y)) := by
  rw [evalBinOpComp_eq, (evalBinOp_cmp_eq .i64 false _ _).2.1,
    decodeScalar_unsigned_of_lt (by rw [toNat_ofNat hx, mod64]; exact hx),
    decodeScalar_unsigned_of_lt (by rw [toNat_ofNat hy, mod64]; exact hy),
    toNat_ofNat hx, toNat_ofNat hy]
  show Except.ok (Val.bool (!(Int.ofNat x == Int.ofNat y))) = _
  rw [int_beq]; rfl

end Proof.Eval
