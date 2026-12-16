prelude
import Init.Omega
import Captured
import Spec
import Proof.Eval
import Proof.Common
import Proof.Sig
import Proof.Arith

/-! The functions that pack 32-bit parts into a word. -/

namespace Proof.ValuePack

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

theorem args32 {a : Nat} (ha : a < 2 ^ 32) :
    [v32 0].map (SymVal.eval (envOf [Spec.u32 a])) = [Spec.u32 a] := by
  show [(v32 0).eval _] = _
  rw [eval_v32 (i := 0) rfl ha]

theorem args32_32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    [v32 0, v32 1].map (SymVal.eval (envOf [Spec.u32 a, Spec.u32 b])) = [Spec.u32 a, Spec.u32 b] := by
  show [(v32 0).eval _, (v32 1).eval _] = _
  rw [eval_v32 (i := 0) rfl ha, eval_v32 (i := 1) rfl hb]

/-! ## A tag over a 32-bit payload -/

def lowLeaf (c : Nat) : SymScalar := .binOp .bitOr (.lit (u64 c)) (.cast .i64 false (.var 0 .i32 false))

theorem low_eval {c t o : Nat} (hc : c = Spec.tagged t 0) (hc' : c < 2 ^ 64) (ho : o < 2 ^ 32) :
    (SymVal.scalar (lowLeaf c)).eval (envOf [Spec.u32 o]) = Spec.u64 (Spec.tagged t o) := by
  have e := eval_binOp (eval_lit64 (envOf [Spec.u32 o]) hc') (wide (i := 0) rfl ho)
    (op_or hc' (lt64 ho))
  exact congrArg Val.scalar (e.trans (congrArg u64 (Arith.tagged_low hc ho)))

theorem leaf16 : Leaf P 16 Captured.body_16 [v32 0] (.scalar (lowLeaf 18445829280035241984)) :=
  ⟨rfl, rfl, rfl⟩
theorem leaf17 : Leaf P 17 Captured.body_17 [v32 0] (.scalar (lowLeaf 18445970017523597312)) :=
  ⟨rfl, rfl, rfl⟩

theorem low :
    (∀ o, o < Spec.two32 →
      Spec.Returns P "rust-path-v1::value::val_ptr" [Spec.u32 o] (Spec.u64 (Spec.tagged 3 o))) ∧
    (∀ i, i < Spec.two32 →
      Spec.Returns P "rust-path-v1::value::val_external_cell" [Spec.u32 i]
        (Spec.u64 (Spec.tagged 5 i))) :=
  ⟨fun o ho => returns leaf16 rfl (args32 ho) (valid32 rfl ho) (low_eval rfl (by decide) ho),
   fun i hi => returns leaf17 rfl (args32 hi) (valid32 rfl hi) (low_eval rfl (by decide) hi)⟩

theorem verified16 : BodyVerified P 16 Captured.body_16 (fun _ => True) := verified leaf16 (cover32 rfl)
theorem verified17 : BodyVerified P 17 Captured.body_17 (fun _ => True) := verified leaf17 (cover32 rfl)

/-! ## `val_static_closure` and `val_small_num` -/

def closureLeaf : SymScalar :=
  .binOp .bitOr
    (.binOp .bitOr (.lit (u64 18445899648779419648))
      (.shift .shl (.binOp .bitAnd (.cast .i64 false (.var 1 .i32 false)) (.lit (u64 16383)))
        (.lit ⟨.i32, true, BitVec.ofNat 128 32⟩)))
    (.cast .i64 false (.var 0 .i32 false))

theorem closure_eval {code tid : Nat} (hc : code < 2 ^ 32) (ht : tid < 2 ^ 32) :
    (SymVal.scalar closureLeaf).eval (envOf [Spec.u32 code, Spec.u32 tid]) =
      Spec.u64 (Spec.tagged 4 (tid % 16384 * Spec.two32 + code)) := by
  let e := envOf [Spec.u32 code, Spec.u32 tid]
  have e1 := eval_binOp (wide (e := e) (i := 1) rfl ht) (eval_lit64 e (n := 16383) (by decide))
    (op_and (lt64 ht) (by decide))
  have e2 := eval_shift e1 (eval_lit32 e true (n := 32) (by decide))
    (op_shl true (and_lt (by decide)) (by decide))
  have e3 := eval_binOp (eval_lit64 e (n := 18445899648779419648) (by decide)) e2
    (op_or (by decide) (mod_lt _))
  have e4 := eval_binOp e3 (wide (e := e) (i := 0) rfl hc)
    (op_or (or_lt (by decide) (mod_lt _)) (lt64 hc))
  exact congrArg Val.scalar (e4.trans (congrArg u64 (Arith.static_closure hc)))

def smallLeaf : SymScalar :=
  .binOp .bitOr
    (.binOp .bitOr (.lit (u64 18446110755011952640))
      (.shift .shl (.cast .i64 false (.var 0 .i32 false)) (.lit ⟨.i32, true, BitVec.ofNat 128 32⟩)))
    (.cast .i64 false (.var 1 .i32 false))

theorem small_eval {sub bits : Nat} (hs : sub < 16384) (hb : bits < 2 ^ 32) :
    (SymVal.scalar smallLeaf).eval (envOf [Spec.u32 sub, Spec.u32 bits]) =
      Spec.u64 (Spec.tagged 7 (sub * Spec.two32 + bits)) := by
  let e := envOf [Spec.u32 sub, Spec.u32 bits]
  have hs' : sub < 2 ^ 32 := Nat.lt_trans hs (by decide)
  have e1 := eval_shift (wide (e := e) (i := 0) rfl hs') (eval_lit32 e true (n := 32) (by decide))
    (op_shl true (lt64 hs') (by decide))
  have e2 := eval_binOp (eval_lit64 e (n := 18446110755011952640) (by decide)) e1
    (op_or (by decide) (mod_lt _))
  have e3 := eval_binOp e2 (wide (e := e) (i := 1) rfl hb)
    (op_or (or_lt (by decide) (mod_lt _)) (lt64 hb))
  exact congrArg Val.scalar (e3.trans (congrArg u64 (Arith.small_num hs hb)))

theorem leaf18 : Leaf P 18 Captured.body_18 [v32 0, v32 1] (.scalar closureLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf19 : Leaf P 19 Captured.body_19 [v32 0, v32 1] (.scalar smallLeaf) := ⟨rfl, rfl, rfl⟩

theorem pairs :
    (∀ code tid, code < Spec.two32 → tid < Spec.two32 →
      Spec.Returns P "rust-path-v1::value::val_static_closure" [Spec.u32 code, Spec.u32 tid]
        (Spec.u64 (Spec.tagged 4 (tid % 16384 * Spec.two32 + code)))) ∧
    (∀ sub bits, sub < 16384 → bits < Spec.two32 →
      Spec.Returns P "rust-path-v1::value::val_small_num" [Spec.u32 sub, Spec.u32 bits]
        (Spec.u64 (Spec.tagged 7 (sub * Spec.two32 + bits)))) :=
  ⟨fun code tid hc ht => returns leaf18 rfl (args32_32 hc ht) (valid32_32 rfl hc ht)
      (closure_eval hc ht),
   fun sub bits hs hb =>
      have hs' : sub < 2 ^ 32 := Nat.lt_trans hs (by decide)
      returns leaf19 rfl (args32_32 hs' hb) (valid32_32 rfl hs' hb) (small_eval hs hb)⟩

theorem verified18 : BodyVerified P 18 Captured.body_18 (fun _ => True) :=
  verified leaf18 (cover32_32 rfl)
theorem verified19 : BodyVerified P 19 Captured.body_19 (fun _ => True) :=
  verified leaf19 (cover32_32 rfl)

/-! ## `val_nominal` -/

def nominalLeaf : SymScalar :=
  .binOp .bitOr
    (.binOp .bitOr
      (.binOp .bitOr (.lit (u64 18446181123756130304))
        (.shift .shl (.binOp .bitAnd (.var 0 .i64 false) (.lit (u64 15)))
          (.lit ⟨.i32, true, BitVec.ofNat 128 42⟩)))
      (.shift .shl (.binOp .bitAnd (.cast .i64 false (.var 1 .i32 false)) (.lit (u64 1023)))
        (.lit ⟨.i32, true, BitVec.ofNat 128 32⟩)))
    (.cast .i64 false (.var 2 .i32 false))

theorem nominal_eval {i n q : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 32) (hq : q < 2 ^ 32) :
    (SymVal.scalar nominalLeaf).eval (envOf [Spec.u64 i, Spec.u32 n, Spec.u32 q]) =
      Spec.u64 (Spec.nominal i n q) := by
  let e := envOf [Spec.u64 i, Spec.u32 n, Spec.u32 q]
  have e1 := eval_binOp (eval_var64 (env := e) (i := 0) rfl hi)
    (eval_lit64 e (n := 15) (by decide)) (op_and hi (by decide))
  have e2 := eval_shift e1 (eval_lit32 e true (n := 42) (by decide))
    (op_shl true (and_lt (by decide)) (by decide))
  have e3 := eval_binOp (eval_lit64 e (n := 18446181123756130304) (by decide)) e2
    (op_or (by decide) (mod_lt _))
  have e4 := eval_binOp (wide (e := e) (i := 1) rfl hn) (eval_lit64 e (n := 1023) (by decide))
    (op_and (lt64 hn) (by decide))
  have e5 := eval_shift e4 (eval_lit32 e true (n := 32) (by decide))
    (op_shl true (and_lt (by decide)) (by decide))
  have e6 := eval_binOp e3 e5 (op_or (or_lt (by decide) (mod_lt _)) (mod_lt _))
  have e7 := eval_binOp e6 (wide (e := e) (i := 2) rfl hq)
    (op_or (or_lt (or_lt (by decide) (mod_lt _)) (mod_lt _)) (lt64 hq))
  exact congrArg Val.scalar (e7.trans (congrArg u64 (Arith.nominal hq)))

theorem leaf20 : Leaf P 20 Captured.body_20 [v64 0, v32 1, v32 2] (.scalar nominalLeaf) :=
  ⟨rfl, rfl, rfl⟩

theorem nominal : ∀ i n q, i < Spec.two64 → n < Spec.two32 → q < Spec.two32 →
    Spec.Returns P "rust-path-v1::value::val_nominal" [Spec.u64 i, Spec.u32 n, Spec.u32 q]
      (Spec.u64 (Spec.nominal i n q)) := fun i n q hi hn hq =>
  returns leaf20 rfl (by
      show [(v64 0).eval _, (v32 1).eval _, (v32 2).eval _] = _
      rw [eval_v64 (i := 0) rfl hi, eval_v32 (i := 1) rfl hn, eval_v32 (i := 2) rfl hq])
    (valid64_32_32 rfl hi hn hq) (nominal_eval hi hn hq)

theorem verified20 : BodyVerified P 20 Captured.body_20 (fun _ => True) :=
  verified leaf20 (cover64_32_32 rfl)

end Proof.ValuePack
