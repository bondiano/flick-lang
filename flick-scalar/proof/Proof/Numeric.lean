prelude
import Init.Omega
import Init.Data.Int.DivMod.Lemmas
import Captured
import Spec
import Proof.Eval
import Proof.Common
import Proof.Sig
import Proof.Arith

/-! `Int` addition, subtraction and multiplication wrap as the numeric policy says. -/

namespace Proof.Numeric

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.MirSymExecCall Anneal.MirSymExec.SymTree Proof.Eval Proof.Common Proof.Sig

abbrev P := Captured.program
abbrev env (a b : Int) : SymEnv := envOf [Spec.i32 a, Spec.i32 b]

theorem bits_lt {v : Int} : Spec.intBits v < 2 ^ 32 := by
  unfold Spec.intBits; rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]; omega

theorem bits_int (v : Int) : (Spec.intBits v : Int) = v % 4294967296 := by
  unfold Spec.intBits; omega

theorem i32_var {vs : List Val} {i : Nat} {v : Int} (he : envOf vs i = Spec.i32 v) :
    (SymScalar.var i .i32 true).eval (envOf vs) = ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits v)⟩ := by
  show (match envOf vs i with
    | .scalar sv => (⟨.i32, true, truncateBitsComp .i32 sv.bits⟩ : ScalarVal)
    | _ => ⟨.i32, true, BitVec.ofNat 128 0⟩) = _
  rw [he]
  show (⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 (Spec.intBits v))⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc32 bits_lt]

theorem lt_mod {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 128 x).toNat < intWidthModulus .i32 := by
  rw [toNat_ofNat (Nat.lt_trans h (by decide)), mod32]; exact h

/-- A result `r` congruent to `n` is the `i32` of `n` wrapped. -/
theorem wrapped {r : Nat} {n : Int} (hr : (r : Int) = n % 4294967296) :
    Val.scalar ⟨.i32, true, BitVec.ofNat 128 r⟩ = Spec.i32 (Flick.FixedWidth.wrap 32 true n) := by
  unfold Spec.i32
  rw [Arith.wrap32]
  have : r = ((if n % 4294967296 < 2147483648 then n % 4294967296 else n % 4294967296 - 4294967296) %
      4294967296).toNat := by
    split <;> omega
  rw [← this]

def args : List SymVal := [.scalar (.var 0 .i32 true), .scalar (.var 1 .i32 true)]

theorem args_eval (a b : Int) : args.map (SymVal.eval (env a b)) = [Spec.i32 a, Spec.i32 b] := by
  show [Val.scalar ((SymScalar.var 0 .i32 true).eval _),
    Val.scalar ((SymScalar.var 1 .i32 true).eval _)] = _
  rw [i32_var (i := 0) rfl, i32_var (i := 1) rfl]; rfl

theorem valid {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 true, .int .i32 true]) (a b : Int) :
    ValidEntryArgs body [Spec.i32 a, Spec.i32 b] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.i32 a) (.int .i32 true) && (checkVal (Spec.i32 b) (.int .i32 true) &&
    true)) = true
  rw [show checkVal (Spec.i32 a) (.int .i32 true) = true from
      checkVal_scalar_of_toNat_lt (lt_mod bits_lt),
    show checkVal (Spec.i32 b) (.int .i32 true) = true from
      checkVal_scalar_of_toNat_lt (lt_mod bits_lt)]
  rfl

theorem cover {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 true, .int .i32 true]) :
    ∀ vals, ValidEntryArgs body vals → ∃ e, args.map (SymVal.eval e) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i32 true, .int .i32 true] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v₀, v₁], h, _ =>
    obtain ⟨n₀, h₀, rfl⟩ := int_arg (args2 h).1
    obtain ⟨n₁, h₁, rfl⟩ := int_arg (args2 h).2
    rw [mod32] at h₀ h₁
    refine ⟨envOf [.scalar ⟨.i32, true, BitVec.ofNat 128 n₀⟩, .scalar ⟨.i32, true, BitVec.ofNat 128 n₁⟩],
      ?_⟩
    show [Val.scalar ⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 n₀)⟩,
      Val.scalar ⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 n₁)⟩] = _
    rw [truncateBitsComp_eq, truncateBitsComp_eq, trunc32 h₀, trunc32 h₁]

/-- The value of `op` on the two arguments. -/
theorem binop_eval {op : BinOp} {a b : Int} {r : Nat}
    (h : evalBinOp op (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits a)⟩)
      (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits b)⟩) =
      .ok (.scalar ⟨.i32, true, BitVec.ofNat 128 r⟩)) :
    (SymVal.scalar (.binOp op (.var 0 .i32 true) (.var 1 .i32 true))).eval (env a b) =
      .scalar ⟨.i32, true, BitVec.ofNat 128 r⟩ :=
  congrArg Val.scalar (eval_binOp (i32_var (i := 0) rfl) (i32_var (i := 1) rfl)
    (by rw [evalBinOpComp_eq, h]))

theorem toNat_bits (v : Int) : (BitVec.ofNat 128 (Spec.intBits v)).toNat = Spec.intBits v :=
  toNat_ofNat (Nat.lt_trans bits_lt (by decide))

theorem add_value (a b : Int) :
    (SymVal.scalar (.binOp .add (.var 0 .i32 true) (.var 1 .i32 true))).eval (env a b) =
      Spec.i32 (Flick.FixedWidth.wrap 32 true (a + b)) := by
  rw [binop_eval (evalBinOp_add_signed_eq .i32 (lt_mod bits_lt) (lt_mod bits_lt)), toNat_bits,
    toNat_bits, mod32]
  apply wrapped
  have := bits_int a; have := bits_int b
  show (((Spec.intBits a + Spec.intBits b) % 4294967296 : Nat) : Int) = _
  omega

theorem sub_value (a b : Int) :
    (SymVal.scalar (.binOp .sub (.var 0 .i32 true) (.var 1 .i32 true))).eval (env a b) =
      Spec.i32 (Flick.FixedWidth.wrap 32 true (a - b)) := by
  rw [binop_eval (evalBinOp_sub_signed_eq .i32 (lt_mod bits_lt) (lt_mod bits_lt)), toNat_bits,
    toNat_bits, mod32]
  apply wrapped
  have := bits_int a; have := bits_int b; have hb : Spec.intBits b < 2 ^ 32 := bits_lt
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl] at hb ⊢
  show (((Spec.intBits a + (4294967296 - Spec.intBits b)) % 4294967296 : Nat) : Int) = _
  omega

theorem mul_value (a b : Int) :
    (SymVal.scalar (.binOp .mul (.var 0 .i32 true) (.var 1 .i32 true))).eval (env a b) =
      Spec.i32 (Flick.FixedWidth.wrap 32 true (a * b)) := by
  rw [binop_eval (evalBinOp_mul_signed_eq .i32 (lt_mod bits_lt) (lt_mod bits_lt)), toNat_bits,
    toNat_bits, mod32]
  apply wrapped
  show (((Spec.intBits a * Spec.intBits b) % 4294967296 : Nat) : Int) = _
  rw [Int.natCast_emod, Int.natCast_mul, bits_int, bits_int]
  show a % 4294967296 * (b % 4294967296) % 4294967296 = _
  rw [← Int.mul_emod]

/-! ## The bodies -/

theorem leaf0 : Leaf P 0 Captured.body_0 args (.scalar (.binOp .add (.var 0 .i32 true) (.var 1 .i32 true))) :=
  ⟨rfl, rfl, rfl⟩
theorem leaf1 : Leaf P 1 Captured.body_1 args (.scalar (.binOp .sub (.var 0 .i32 true) (.var 1 .i32 true))) :=
  ⟨rfl, rfl, rfl⟩
theorem leaf2 : Leaf P 2 Captured.body_2 args (.scalar (.binOp .mul (.var 0 .i32 true) (.var 1 .i32 true))) :=
  ⟨rfl, rfl, rfl⟩

theorem ops :
    Spec.IntOp P "rust-path-v1::numeric::int_add" (fun a b => Flick.FixedWidth.wrap 32 true (a + b)) ∧
    Spec.IntOp P "rust-path-v1::numeric::int_sub" (fun a b => Flick.FixedWidth.wrap 32 true (a - b)) ∧
    Spec.IntOp P "rust-path-v1::numeric::int_mul" (fun a b => Flick.FixedWidth.wrap 32 true (a * b)) :=
  ⟨fun a b _ _ => returns leaf0 rfl (args_eval a b) (valid rfl a b) (add_value a b),
   fun a b _ _ => returns leaf1 rfl (args_eval a b) (valid rfl a b) (sub_value a b),
   fun a b _ _ => returns leaf2 rfl (args_eval a b) (valid rfl a b) (mul_value a b)⟩

theorem verified0 : BodyVerified P 0 Captured.body_0 (fun _ => True) := verified leaf0 (cover rfl)
theorem verified1 : BodyVerified P 1 Captured.body_1 (fun _ => True) := verified leaf1 (cover rfl)
theorem verified2 : BodyVerified P 2 Captured.body_2 (fun _ => True) := verified leaf2 (cover rfl)

end Proof.Numeric
