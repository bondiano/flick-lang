prelude
import Init.Omega
import Init.Data.Int.DivMod.Lemmas
import Spec
import Proof.Eval
import Proof.Common
import Proof.Numeric
import Proof.Step

/-! What `/` and `%` compute on `Int`s, and the guards `int_div` and `int_rem`
test before dividing. -/

namespace Proof.DivValue

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.InitLemmas Proof.Eval Proof.Common Proof.Numeric Proof.Step

/-! ## Integers -/

theorem tdiv_eq : ∀ a b : Int, intTdiv a b = Int.tdiv a b
  | .ofNat _, .ofNat _ | .ofNat _, .negSucc _ | .negSucc _, .ofNat _ | .negSucc _, .negSucc _ => rfl

theorem tmod_eq : ∀ a b : Int, intTmod a b = Int.tmod a b
  | .ofNat _, .ofNat _ | .ofNat _, .negSucc _ | .negSucc _, .ofNat _ | .negSucc _, .negSucc _ => rfl

theorem nat_mod (x y : Nat) : Nat.mod x y = x % y := rfl

theorem p32 : (2 : Nat) ^ 32 = 4294967296 := rfl

/-- A signed scalar decodes to the integer it was truncated from when that fits. -/
theorem decode_trunc {w : IntWidth} {n : Int} (hM : intWidthModulus w = 2 * intWidthHalfModulus w)
    (hlo : -(intWidthHalfModulus w : Int) ≤ n) (hhi : n < intWidthHalfModulus w) :
    decodeScalar ⟨w, true, truncateBits w (bvOfInt 128 n)⟩ = n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast] at hhi
    have ht := truncateBits_bvOfInt_ofNat_toNat w k
    rw [nat_mod, Nat.mod_eq_of_lt (by omega)] at ht
    rw [decodeScalar_signed_of_lt_half (by rw [ht]; omega), ht]
  | negSucc m =>
    rw [Int.negSucc_eq] at hlo
    have ht := truncateBits_bvOfInt_negSucc_toNat w m
    rw [nat_mod, Nat.mod_eq_of_lt (by omega)] at ht
    rw [decodeScalar_signed_of_ge_half (by rw [ht]; omega) (by rw [ht]; omega), ht]
    exact congrArg Int.negSucc (by omega)

/-- The bits of an `Int` result. -/
theorem bits_of (n : Int) :
    truncateBits .i32 (bvOfInt 128 n) = BitVec.ofNat 128 (Spec.intBits n) := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_bits]
  unfold Spec.intBits
  cases n with
  | ofNat k => rw [truncateBits_bvOfInt_ofNat_toNat, mod32, nat_mod, p32, Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    rw [truncateBits_bvOfInt_negSucc_toNat, mod32, nat_mod, p32, Int.negSucc_eq]; omega

theorem i32_bits (n : Int) :
    Val.scalar ⟨.i32, true, truncateBits .i32 (bvOfInt 128 n)⟩ =
      Spec.i32 (Flick.FixedWidth.wrap 32 true n) := by
  rw [bits_of]; exact wrapped (bits_int n)

theorem decode32 {a : Int} (h : Spec.IsI32 a) :
    decodeScalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits a)⟩ = a := by
  unfold Spec.IsI32 at h
  rw [← bits_of]
  exact decode_trunc rfl (by show -((2147483648 : Nat) : Int) ≤ a; omega)
    (by show a < ((2147483648 : Nat) : Int); omega)

theorem beq_false {x y : Int} (h : x ≠ y) : (x == y) = false := by
  cases hb : (x == y)
  · rfl
  · exact absurd (eq_of_beq hb) h

theorem isI32 {k : Int} (h : -2147483648 ≤ k ∧ k < 2147483648 := by decide) : Spec.IsI32 k := h

/-! ## Values -/

theorem div_value {a b : Int} (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b ≠ -1) :
    evalBinOp .div (Spec.i32 a) (Spec.i32 b) =
      .ok (Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b)) := by
  show evalBinOp .div (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits a)⟩)
    (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits b)⟩) = _
  rw [evalBinOp_div_eq .i32 true _ _ (by rw [decode32 hb]; exact beq_false h0)
      (by rw [decode32 hb, beq_false h1, Bool.and_false, Bool.and_false]),
    decode32 ha, decode32 hb, tdiv_eq, i32_bits, Flick.FixedWidth.safeDiv, ite_eq_right h0]

theorem rem_value {a b : Int} (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b ≠ -1) :
    evalBinOp .rem (Spec.i32 a) (Spec.i32 b) =
      .ok (Spec.i32 (Flick.FixedWidth.safeRem 32 true a b)) := by
  show evalBinOp .rem (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits a)⟩)
    (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits b)⟩) = _
  rw [evalBinOp_rem_eq .i32 true _ _ (by rw [decode32 hb]; exact beq_false h0)
      (by rw [decode32 hb, beq_false h1, Bool.and_false, Bool.and_false]),
    decode32 ha, decode32 hb, tmod_eq, i32_bits, Flick.FixedWidth.safeRem, ite_eq_right h0]

theorem checkVal_i32 (v : Int) : checkVal (Spec.i32 v) (.int .i32 true) = true :=
  checkVal_scalar_of_toNat_lt (lt_mod bits_lt)

theorem var32 {env : SymEnv} {i : Nat} {v : Int} (he : env i = Spec.i32 v) :
    (SymScalar.var i .i32 true).eval env = ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits v)⟩ := by
  show (match env i with
    | .scalar sv => (⟨.i32, true, truncateBitsComp .i32 sv.bits⟩ : ScalarVal)
    | _ => ⟨.i32, true, BitVec.ofNat 128 0⟩) = _
  rw [he]
  show (⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 (Spec.intBits v))⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc32 bits_lt]

/-- `x == k` on an `Int` argument. -/
theorem cmp_eq {env : SymEnv} {i : Nat} {x k : Int}
    (he : (SymScalar.var i .i32 true).eval env = ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits x)⟩)
    (hx : Spec.IsI32 x) (hk : Spec.IsI32 k) :
    (SymBool.cmp .eq (.var i .i32 true) (.lit ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits k)⟩)).eval
      env = (x == k) := by
  rw [SymBool.eval, he, eval_lit32 env true bits_lt, evalBinOpComp_eq,
    (evalBinOp_cmp_eq .i32 true _ _).1, decode32 hx, decode32 hk]

theorem and_false_left {env : SymEnv} {l r : SymBool} (h : l.eval env = false) :
    (SymBool.bin .bitAnd l r).eval env = false := by
  rw [SymBool.eval, h]
  cases r.eval env <;> rfl

/-- The `Int` argument `i` as a symbolic value. -/
theorem arg_val {env : SymEnv} {i : Nat} {v : Int} (he : env i = Spec.i32 v) :
    (SymVal.scalar (.var i .i32 true)).eval env = Spec.i32 v :=
  congrArg Val.scalar (var32 he)

/-- The guard `b == k` on the divisor. -/
def onB (k : Int) : SymBool :=
  .cmp .eq (.var 1 .i32 true) (.lit ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits k)⟩)

/-- The overflow guard `b == -1 & a == MIN`. -/
def overflow : SymBool :=
  .bin .bitAnd (onB (-1))
    (.cmp .eq (.var 0 .i32 true) (.lit ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits (-2147483648))⟩))

theorem onB_eval {a b k : Int} (hb : Spec.IsI32 b) (hk : Spec.IsI32 k) :
    (onB k).eval (env a b) = (b == k) :=
  cmp_eq (var32 (env := env a b) (i := 1) (v := b) rfl) hb hk

theorem onB_true {a b k : Int} (hb : Spec.IsI32 b) (hk : Spec.IsI32 k) (h : b = k) :
    (onB k).eval (env a b) = true := by
  rw [onB_eval hb hk, h]; exact beq_self_eq_true k

theorem onB_false {a b k : Int} (hb : Spec.IsI32 b) (hk : Spec.IsI32 k) (h : b ≠ k) :
    (onB k).eval (env a b) = false := by
  rw [onB_eval hb hk]; exact beq_false h

theorem zero_value (a b : Int) (h0 : b = 0) :
    (SymVal.conc (Spec.i32 0)).eval (env a b) = Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b) := by
  rw [h0]; rfl

theorem ofNat_toNat (x : BitVec 128) : BitVec.ofNat 128 x.toNat = x :=
  bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt x.isLt)

/-- A signed-to-signed cast keeps the integer and truncates its bits. -/
theorem cast_signed (w w' : IntWidth) (bits : BitVec 128) :
    evalIntToIntCastComp (.scalar ⟨w, true, bits⟩) (.int w' true) =
      .ok (.scalar ⟨w', true, truncateBits w' (bvOfInt 128 (decodeScalar ⟨w, true, bits⟩))⟩) := by
  rw [evalIntToIntCastComp_eq]
  show Except.ok (Val.scalar ⟨w', true, truncateBits w'
    (BitVec.ofNat 128 (bvOfInt 128 (decodeScalar ⟨w, true, bits⟩)).toNat)⟩) = _
  rw [ofNat_toNat]

theorem decode64 {n : Int} (hlo : -9223372036854775808 ≤ n) (hhi : n < 9223372036854775808) :
    decodeScalar ⟨.i64, true, truncateBits .i64 (bvOfInt 128 n)⟩ = n :=
  decode_trunc rfl (by show -((9223372036854775808 : Nat) : Int) ≤ n; omega)
    (by show n < ((9223372036854775808 : Nat) : Int); omega)

theorem zero_rem (a b : Int) (h : b = 0 ∨ b = -1) :
    (SymVal.conc (Spec.i32 0)).eval (env a b) = Spec.i32 (Flick.FixedWidth.safeRem 32 true a b) := by
  cases h with
  | inl h0 => rw [h0]; rfl
  | inr h1 =>
    rw [h1]
    show Spec.i32 0 = Spec.i32 (Flick.FixedWidth.safeRem 32 true a (-1))
    rw [Flick.FixedWidth.safeRem, ite_eq_right (by decide), Int.tmod_neg, Int.tmod_one]
    rfl

/-! ## Calls and arguments -/

/-- A run of a body proves the call returns `out`. -/
theorem returns {defId : DefId} {body : Body} {name : String} {vals : List Val} {out : Val}
    (hBody : Trusted.MirSemantics.getElem? P.bodies defId = some body) (hId : body.identity = name)
    (hAdm : BodyStaticAdmitted P body = true) (hArgs : ValidEntryArgs body vals)
    (hNoCall : bodyHasAnyCall body = false) (hRuns : ∃ fuel, Runs body fuel vals out) :
    Spec.Returns P name vals out :=
  let ⟨_, h⟩ := hRuns
  let r := behavior_of_runs hBody hAdm hArgs hNoCall h
  ⟨defId, body, hBody, hId, r.1, r.2⟩

theorem i32_of_nat {n : Nat} (h : n < 2 ^ 32) :
    ∃ a, Spec.IsI32 a ∧ Spec.i32 a = .scalar ⟨.i32, true, BitVec.ofNat 128 n⟩ := by
  rw [p32] at h
  have e : ((if n < 2147483648 then (n : Int) else (n : Int) - 4294967296) % 4294967296).toNat = n := by
    split <;> omega
  refine ⟨if n < 2147483648 then (n : Int) else (n : Int) - 4294967296, ?_, ?_⟩
  · unfold Spec.IsI32; split <;> omega
  · unfold Spec.i32; rw [e]

/-- Every valid argument list is two `Int`s. -/
theorem vals_of {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 true, .int .i32 true]) :
    ∀ vals, ValidEntryArgs body vals →
      ∃ a b, Spec.IsI32 a ∧ Spec.IsI32 b ∧ vals = [Spec.i32 a, Spec.i32 b] := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i32 true, .int .i32 true] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v₀, v₁], h, _ =>
    obtain ⟨n₀, h₀, rfl⟩ := int_arg (args2 h).1
    obtain ⟨n₁, h₁, rfl⟩ := int_arg (args2 h).2
    rw [mod32] at h₀ h₁
    obtain ⟨a, ha, ea⟩ := i32_of_nat h₀
    obtain ⟨b, hb, eb⟩ := i32_of_nat h₁
    exact ⟨a, b, ha, hb, by rw [ea, eb]⟩

end Proof.DivValue
