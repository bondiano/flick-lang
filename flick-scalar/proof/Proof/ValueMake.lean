prelude
import Init.Omega
import Captured
import Spec
import Proof.Eval
import Proof.Common
import Proof.Sig
import Proof.Arith

/-! The functions that build a word. -/

namespace Proof.ValueMake

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.MirSymExecCall Anneal.MirSymExec.SymTree Proof.Eval Proof.Common Proof.Sig

abbrev P := Captured.program

theorem and_lt {a b : Nat} (hb : b < 2 ^ 64) : a &&& b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right hb

theorem mod_lt (n : Nat) : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem or_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a ||| b < 2 ^ 64 :=
  Nat.or_lt_two_pow ha hb

theorem lt64 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)

/-- A `u32` argument widened to `u64`. -/
theorem wide {e : SymEnv} {i n : Nat} (he : e i = .scalar (u32 n)) (h : n < 2 ^ 32) :
    (SymScalar.cast .i64 false (.var i .i32 false)).eval e = u64 n :=
  eval_cast (eval_var32 he h) (cast_32_64 h)

/-! ## `make_tagged_bits` -/

def makeLeaf : SymScalar :=
  .binOp .bitOr
    (.binOp .bitOr (.lit (u64 18445618173802708992))
      (.shift .shl (.binOp .bitAnd (.var 0 .i64 false) (.lit (u64 15)))
        (.lit ⟨.i32, false, BitVec.ofNat 128 46⟩)))
    (.binOp .bitAnd (.var 1 .i64 false) (.lit (u64 70368744177663)))

theorem make_eval {t q : Nat} (ht : t < 2 ^ 64) (hq : q < 2 ^ 64) :
    (SymVal.scalar makeLeaf).eval (envOf [Spec.u64 t, Spec.u64 q]) =
      Spec.u64 (Spec.tagged t q) := by
  let e := envOf [Spec.u64 t, Spec.u64 q]
  have e1 := eval_binOp (eval_var64 (env := e) (i := 0) rfl ht)
    (eval_lit64 e (n := 15) (by decide)) (op_and ht (by decide))
  have e2 := eval_shift e1 (eval_lit32 e false (n := 46) (by decide))
    (op_shl false (and_lt (by decide)) (by decide))
  have e3 := eval_binOp (eval_lit64 e (n := 18445618173802708992) (by decide)) e2
    (op_or (by decide) (mod_lt _))
  have e4 := eval_binOp (eval_var64 (env := e) (i := 1) rfl hq)
    (eval_lit64 e (n := 70368744177663) (by decide)) (op_and hq (by decide))
  have e5 := eval_binOp e3 e4 (op_or (or_lt (by decide) (mod_lt _)) (and_lt (by decide)))
  exact congrArg Val.scalar (e5.trans (congrArg u64 Arith.tagged_bits))

theorem leaf11 : Leaf P 11 Captured.body_11 [v64 0, v64 1] (.scalar makeLeaf) := ⟨rfl, rfl, rfl⟩

theorem make : ∀ t q, t < Spec.two64 → q < Spec.two64 →
    Spec.Returns P "rust-path-v1::value::make_tagged_bits" [Spec.u64 t, Spec.u64 q]
      (Spec.u64 (Spec.tagged t q)) := fun t q ht hq =>
  returns leaf11 rfl (by
      show [(v64 0).eval _, (v64 1).eval _] = _
      rw [eval_v64 (i := 0) rfl ht, eval_v64 (i := 1) rfl hq])
    (valid64_64 rfl ht hq) (make_eval ht hq)

theorem verified11 : BodyVerified P 11 Captured.body_11 (fun _ => True) :=
  verified leaf11 (cover64_64 rfl)

/-! ## Constants -/

theorem leaf12 : Leaf P 12 Captured.body_12 [] (.conc (Spec.u64 (Spec.tagged 0 0))) := ⟨rfl, rfl, rfl⟩
theorem leaf13 : Leaf P 13 Captured.body_13 [] (.conc (Spec.u64 (Spec.tagged 14 0))) := ⟨rfl, rfl, rfl⟩
theorem leaf14 : Leaf P 14 Captured.body_14 [] (.conc (Spec.u64 (Spec.tagged 15 0))) := ⟨rfl, rfl, rfl⟩
theorem leaf15 : Leaf P 15 Captured.body_15 [] (.conc (Spec.u64 (Spec.tagged 6 0))) := ⟨rfl, rfl, rfl⟩

theorem constants :
    Spec.Returns P "rust-path-v1::value::val_unit" [] (Spec.u64 (Spec.tagged 0 0)) ∧
    Spec.Returns P "rust-path-v1::value::val_initializing" [] (Spec.u64 (Spec.tagged 14 0)) ∧
    Spec.Returns P "rust-path-v1::value::val_uninit" [] (Spec.u64 (Spec.tagged 15 0)) ∧
    Spec.Returns P "rust-path-v1::value::val_reuse_null" [] (Spec.u64 (Spec.tagged 6 0)) :=
  ⟨returns leaf12 rfl rfl (valid0 rfl) rfl, returns leaf13 rfl rfl (valid0 rfl) rfl,
   returns leaf14 rfl rfl (valid0 rfl) rfl, returns leaf15 rfl rfl (valid0 rfl) rfl⟩

theorem verified12 : BodyVerified P 12 Captured.body_12 (fun _ => True) := verified leaf12 (cover0 rfl)
theorem verified13 : BodyVerified P 13 Captured.body_13 (fun _ => True) := verified leaf13 (cover0 rfl)
theorem verified14 : BodyVerified P 14 Captured.body_14 (fun _ => True) := verified leaf14 (cover0 rfl)
theorem verified15 : BodyVerified P 15 Captured.body_15 (fun _ => True) := verified leaf15 (cover0 rfl)

/-! ## `val_bool` -/

def boolTree : SymPathTree :=
  .splitBool (.var 0) (.ret (.conc (Spec.u64 (Spec.tagged 1 0))) [])
    (.ret (.conc (Spec.u64 (Spec.tagged 1 1))) [])

theorem found16 : Trusted.MirSemantics.getElem? P.bodies 16 = some Captured.body_16 := rfl
theorem adm16 : BodyStaticAdmitted P Captured.body_16 = true := rfl
theorem tree16 : symProgExecTree (entryProgForBody P 16) [] 64
    (symProgEntry 16 Captured.body_16 [.bool (.var 0)]) = some boolTree := rfl

theorem bool_holds (b : Bool) {post : Val → Prop}
    (hf : b = false → post (Spec.u64 (Spec.tagged 1 0)))
    (ht : b = true → post (Spec.u64 (Spec.tagged 1 1))) :
    SymTreeHolds (entryProgForBody P 16) (envOf [.bool b]) post boolTree :=
  ⟨fun h => ⟨rfl, hf h⟩, fun h => ⟨rfl, ht h⟩⟩

theorem val_bool : ∀ b, Spec.Returns P "rust-path-v1::value::val_bool" [.bool b]
    (Spec.u64 (Spec.tagged 1 (if b then 1 else 0))) := fun b =>
  returns_of_tree found16 rfl adm16 rfl rfl tree16
    (bool_holds b (fun h => by subst h; rfl) (fun h => by subst h; rfl))

theorem verified16 : BodyVerified P 16 Captured.body_16 (fun _ => True) := by
  refine verified_of_tree found16 adm16 tree16 (fun e => ⟨fun _ => ⟨rfl, trivial⟩,
    fun _ => ⟨rfl, trivial⟩⟩) fun vals hValid => ?_
  have h : checkArgsMatch vals [.bool] = true := hValid
  match vals, h, args_length h with
  | [v], h, _ =>
    obtain ⟨b, rfl⟩ := checkVal_bool_iff.mp (args1 h)
    exact ⟨envOf [.bool b], rfl⟩

/-! ## `val_int` -/

def intLeaf : SymScalar :=
  .binOp .bitOr (.lit (u64 18445758911291064320))
    (.cast .i64 false (.cast .i32 false (.var 0 .i32 true)))

theorem int_bits {v : Int} (hv : Spec.IsI32 v) : Spec.intBits v < 2 ^ 32 := by
  obtain ⟨_, _⟩ : -2147483648 ≤ v ∧ v < 2147483648 := hv
  unfold Spec.intBits; rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]; omega

theorem int_var {v : Int} (hv : Spec.IsI32 v) :
    (SymScalar.var 0 .i32 true).eval (envOf [Spec.i32 v]) =
      ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits v)⟩ := by
  show (⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 (Spec.intBits v))⟩ : ScalarVal) = _
  rw [truncateBitsComp_eq, trunc32 (int_bits hv)]

theorem int_eval {v : Int} (hv : Spec.IsI32 v) :
    (SymVal.scalar intLeaf).eval (envOf [Spec.i32 v]) = Spec.u64 (Spec.tagged 2 (Spec.intBits v)) := by
  have hb := int_bits hv
  have hc : evalIntToIntCastComp (.scalar ⟨.i32, true, BitVec.ofNat 128 (Spec.intBits v)⟩)
      (.int .i32 false) = .ok (.scalar (u32 (Spec.intBits v))) := by
    rw [evalIntToIntCastComp_eq, evalIntToIntCast_signed_same_width false rfl
      (by rw [toNat_ofNat (lt64 hb), mod32]; exact hb)]
  have c1 := eval_cast (int_var hv) hc
  have c2 := eval_cast c1 (cast_32_64 hb)
  have e := eval_binOp (eval_lit64 _ (n := 18445758911291064320) (by decide)) c2
    (op_or (by decide) (lt64 hb))
  exact congrArg Val.scalar (e.trans (congrArg u64 (Arith.tagged_low rfl hb)))

theorem valid_i32 {v : Int} (hv : Spec.IsI32 v) : ValidEntryArgs Captured.body_17 [Spec.i32 v] := by
  have hb := int_bits hv
  have hl : (BitVec.ofNat 128 (Spec.intBits v)).toNat < intWidthModulus .i32 := by
    rw [toNat_ofNat (lt64 hb), mod32]; exact hb
  unfold ValidEntryArgs
  show (checkVal (Spec.i32 v) (.int .i32 true) && true) = true
  rw [show checkVal (Spec.i32 v) (.int .i32 true) = true from checkVal_scalar_of_toNat_lt hl]
  rfl

theorem leaf17 : Leaf P 17 Captured.body_17 [.scalar (.var 0 .i32 true)] (.scalar intLeaf) :=
  ⟨rfl, rfl, rfl⟩

theorem val_int : ∀ v, Spec.IsI32 v → Spec.Returns P "rust-path-v1::value::val_int" [Spec.i32 v]
    (Spec.u64 (Spec.tagged 2 (Spec.intBits v))) := fun v hv =>
  returns leaf17 rfl (by
      show [Val.scalar ((SymScalar.var 0 .i32 true).eval _)] = _
      rw [int_var hv]; rfl)
    (valid_i32 hv) (int_eval hv)

theorem verified17 : BodyVerified P 17 Captured.body_17 (fun _ => True) := by
  refine verified leaf17 fun vals hValid => ?_
  have h : checkArgsMatch vals [.int .i32 true] = true := hValid
  match vals, h, args_length h with
  | [v], h, _ =>
    obtain ⟨n, hn, rfl⟩ := int_arg (args1 h)
    rw [mod32] at hn
    refine ⟨envOf [.scalar ⟨.i32, true, BitVec.ofNat 128 n⟩], ?_⟩
    show [Val.scalar ((SymScalar.var 0 .i32 true).eval _)] = _
    show [Val.scalar ⟨.i32, true, truncateBitsComp .i32 (BitVec.ofNat 128 n)⟩] = _
    rw [truncateBitsComp_eq, trunc32 hn]

end Proof.ValueMake
