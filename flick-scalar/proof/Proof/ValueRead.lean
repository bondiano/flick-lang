prelude
import Init.Omega
import Captured
import Spec
import Proof.Eval
import Proof.Common
import Proof.Sig
import Proof.Arith

/-! The functions that read a word: its tag, payloads and nominal parts. -/

namespace Proof.ValueRead

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.MirSymExecCall Anneal.MirSymExec.SymTree Proof.Eval Proof.Common Proof.Sig

abbrev P := Captured.program
abbrev env (w : Nat) : SymEnv := envOf [Spec.u64 w]

theorem eval_cmp {e : SymEnv} {op : BinOp} {l r : SymScalar} {x y : ScalarVal} {b : Bool}
    (hl : l.eval e = x) (hr : r.eval e = y)
    (h : evalBinOpComp op (.scalar x) (.scalar y) = .ok (.bool b)) :
    (SymBool.cmp op l r).eval e = b := by
  rw [SymBool.eval, hl, hr, h]

theorem w0 {w : Nat} (hw : w < 2 ^ 64) : (SymScalar.var 0 .i64 false).eval (env w) = u64 w :=
  eval_var64 rfl hw

theorem shr {w k : Nat} (s : Bool) (hw : w < 2 ^ 64) (hk : k < 64) :
    (SymScalar.shift .shr (.var 0 .i64 false) (.lit ⟨.i32, s, BitVec.ofNat 128 k⟩)).eval (env w) =
      u64 (w / 2 ^ k) :=
  eval_shift (w0 hw) (eval_lit32 _ s (by omega)) (op_shr s hw hk)

theorem div_lt {w k : Nat} (hw : w < 2 ^ 64) : w / 2 ^ k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw

theorem and_lt {a b : Nat} (hb : b < 2 ^ 64) : a &&& b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right hb

/-! ## Tagged -/

def isTaggedLeaf : SymBool :=
  .cmp .eq (.binOp .bitAnd (.var 0 .i64 false) (.lit (u64 18445618173802708992)))
    (.lit (u64 18445618173802708992))

theorem isTagged_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.bool isTaggedLeaf).eval (env w) = .bool (Spec.isTagged w) := by
  have e := eval_binOp (w0 hw) (eval_lit64 (env w) (n := 18445618173802708992) (by decide))
    (op_and hw (by decide))
  have c := eval_cmp e (eval_lit64 (env w) (n := 18445618173802708992) (by decide))
    (op_eq64 (and_lt (by decide)) (by decide))
  show Val.bool (isTaggedLeaf.eval (env w)) = _
  rw [show isTaggedLeaf.eval (env w) = _ from c, Arith.is_tagged hw]

def isF64Leaf : SymBool :=
  .cmp .ne (.binOp .bitAnd (.var 0 .i64 false) (.lit (u64 18445618173802708992)))
    (.lit (u64 18445618173802708992))

theorem isF64_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.bool isF64Leaf).eval (env w) = .bool (!Spec.isTagged w) := by
  have e := eval_binOp (w0 hw) (eval_lit64 (env w) (n := 18445618173802708992) (by decide))
    (op_and hw (by decide))
  have c := eval_cmp e (eval_lit64 (env w) (n := 18445618173802708992) (by decide))
    (op_ne64 (and_lt (by decide)) (by decide))
  show Val.bool (isF64Leaf.eval (env w)) = _
  rw [show isF64Leaf.eval (env w) = _ from c, Arith.not_tagged hw]

/-! ## Fields -/

def tagLeaf : SymScalar :=
  .binOp .bitAnd (.shift .shr (.var 0 .i64 false) (.lit ⟨.i32, false, BitVec.ofNat 128 46⟩))
    (.lit (u64 15))

theorem tag_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar tagLeaf).eval (env w) = Spec.u64 (Spec.tagOf w) := by
  have e := eval_binOp (shr false hw (k := 46) (by decide))
    (eval_lit64 (env w) (n := 15) (by decide)) (op_and (div_lt hw) (by decide))
  exact congrArg Val.scalar (e.trans (congrArg u64 (Arith.tag_of w)))

def payloadLeaf : SymScalar := .binOp .bitAnd (.var 0 .i64 false) (.lit (u64 70368744177663))

theorem payload_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar payloadLeaf).eval (env w) = Spec.u64 (Spec.payloadOf w) := by
  have e := eval_binOp (w0 hw) (eval_lit64 (env w) (n := 70368744177663) (by decide))
    (op_and hw (by decide))
  exact congrArg Val.scalar (e.trans (congrArg u64 (Arith.payload_of w)))

def payload32Leaf : SymScalar :=
  .cast .i32 false (.binOp .bitAnd (.var 0 .i64 false) (.lit (u64 4294967295)))

theorem payload32_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar payload32Leaf).eval (env w) = Spec.u32 (Spec.payload32Of w) := by
  have e := eval_binOp (w0 hw) (eval_lit64 (env w) (n := 4294967295) (by decide))
    (op_and hw (by decide))
  have c := eval_cast e (cast_64_32 (and_lt (by decide)))
  exact congrArg Val.scalar (c.trans (congrArg u32 (Arith.payload32_of w)))

def subtagLeaf : SymScalar :=
  .cast .i32 false (.binOp .bitAnd
    (.shift .shr (.var 0 .i64 false) (.lit ⟨.i32, false, BitVec.ofNat 128 32⟩)) (.lit (u64 16383)))

theorem subtag_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar subtagLeaf).eval (env w) = Spec.u32 (Spec.subtagOf w) := by
  have e := eval_binOp (shr false hw (k := 32) (by decide))
    (eval_lit64 (env w) (n := 16383) (by decide)) (op_and (div_lt hw) (by decide))
  have c := eval_cast e (cast_64_32 (and_lt (by decide)))
  exact congrArg Val.scalar (c.trans (congrArg u32 (Arith.subtag_of w)))

def innerLeaf : SymScalar :=
  .binOp .bitAnd (.shift .shr (.var 0 .i64 false) (.lit ⟨.i32, true, BitVec.ofNat 128 42⟩))
    (.lit (u64 15))

theorem inner_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar innerLeaf).eval (env w) = Spec.u64 (Spec.nominalInnerOf w) := by
  have e := eval_binOp (shr true hw (k := 42) (by decide))
    (eval_lit64 (env w) (n := 15) (by decide)) (op_and (div_lt hw) (by decide))
  exact congrArg Val.scalar (e.trans (congrArg u64 (Arith.nominal_inner w)))

def idLeaf : SymScalar :=
  .cast .i32 false (.binOp .bitAnd
    (.shift .shr (.var 0 .i64 false) (.lit ⟨.i32, true, BitVec.ofNat 128 32⟩)) (.lit (u64 1023)))

theorem id_eval {w : Nat} (hw : w < 2 ^ 64) :
    (SymVal.scalar idLeaf).eval (env w) = Spec.u32 (Spec.nominalIdOf w) := by
  have e := eval_binOp (shr true hw (k := 32) (by decide))
    (eval_lit64 (env w) (n := 1023) (by decide)) (op_and (div_lt hw) (by decide))
  have c := eval_cast e (cast_64_32 (and_lt (by decide)))
  exact congrArg Val.scalar (c.trans (congrArg u32 (Arith.nominal_id w)))

/-! ## The bodies -/

theorem leaf5 : Leaf P 5 Captured.body_5 [v64 0] (.bool isTaggedLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf6 : Leaf P 6 Captured.body_6 [v64 0] (.bool isF64Leaf) := ⟨rfl, rfl, rfl⟩
theorem leaf7 : Leaf P 7 Captured.body_7 [v64 0] (.scalar tagLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf8 : Leaf P 8 Captured.body_8 [v64 0] (.scalar payloadLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf9 : Leaf P 9 Captured.body_9 [v64 0] (.scalar payload32Leaf) := ⟨rfl, rfl, rfl⟩
theorem leaf10 : Leaf P 10 Captured.body_10 [v64 0] (.scalar subtagLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf23 : Leaf P 23 Captured.body_23 [v64 0] (.bool isTaggedLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf24 : Leaf P 24 Captured.body_24 [v64 0] (.scalar tagLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf25 : Leaf P 25 Captured.body_25 [v64 0] (.scalar payload32Leaf) := ⟨rfl, rfl, rfl⟩
theorem leaf26 : Leaf P 26 Captured.body_26 [v64 0] (.scalar innerLeaf) := ⟨rfl, rfl, rfl⟩
theorem leaf27 : Leaf P 27 Captured.body_27 [v64 0] (.scalar idLeaf) := ⟨rfl, rfl, rfl⟩

theorem args {w : Nat} (hw : w < 2 ^ 64) : [v64 0].map (SymVal.eval (env w)) = [Spec.u64 w] := by
  show [(v64 0).eval _] = _
  rw [eval_v64 (i := 0) rfl hw]

/-- A one-word reader returns `f w` for every word `w`. -/
theorem word1 {defId : DefId} {body : Body} {name : String} {e : SymVal} {f : Nat → Val}
    (l : Leaf P defId body [v64 0] e) (hId : body.identity = name)
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    (hv : ∀ w, w < 2 ^ 64 → e.eval (env w) = f w) : Spec.Word1 P name f :=
  fun w hw => returns l hId (args hw) (valid64 hp hw) (hv w hw)

theorem reads :
    Spec.Word1 P "rust-path-v1::value::is_tagged_bits" (fun w => .bool (Spec.isTagged w)) ∧
    Spec.Word1 P "rust-path-v1::value::is_f64_bits" (fun w => .bool (!Spec.isTagged w)) ∧
    Spec.Word1 P "rust-path-v1::value::tag_of_bits" (fun w => Spec.u64 (Spec.tagOf w)) ∧
    Spec.Word1 P "rust-path-v1::value::payload_of_bits" (fun w => Spec.u64 (Spec.payloadOf w)) ∧
    Spec.Word1 P "rust-path-v1::value::payload32_of_bits"
      (fun w => Spec.u32 (Spec.payload32Of w)) ∧
    Spec.Word1 P "rust-path-v1::value::subtag_of_bits" (fun w => Spec.u32 (Spec.subtagOf w)) ∧
    Spec.Word1 P "rust-path-v1::value::is_tagged" (fun w => .bool (Spec.isTagged w)) ∧
    Spec.Word1 P "rust-path-v1::value::val_tag" (fun w => Spec.u64 (Spec.tagOf w)) ∧
    Spec.Word1 P "rust-path-v1::value::val_payload32" (fun w => Spec.u32 (Spec.payload32Of w)) ∧
    Spec.Word1 P "rust-path-v1::value::nominal_inner_tag"
      (fun w => Spec.u64 (Spec.nominalInnerOf w)) ∧
    Spec.Word1 P "rust-path-v1::value::nominal_tag_id" (fun w => Spec.u32 (Spec.nominalIdOf w)) :=
  ⟨word1 leaf5 rfl rfl (fun _ hw => isTagged_eval hw), word1 leaf6 rfl rfl (fun _ hw => isF64_eval hw),
   word1 leaf7 rfl rfl (fun _ hw => tag_eval hw), word1 leaf8 rfl rfl (fun _ hw => payload_eval hw),
   word1 leaf9 rfl rfl (fun _ hw => payload32_eval hw),
   word1 leaf10 rfl rfl (fun _ hw => subtag_eval hw),
   word1 leaf23 rfl rfl (fun _ hw => isTagged_eval hw),
   word1 leaf24 rfl rfl (fun _ hw => tag_eval hw),
   word1 leaf25 rfl rfl (fun _ hw => payload32_eval hw),
   word1 leaf26 rfl rfl (fun _ hw => inner_eval hw), word1 leaf27 rfl rfl (fun _ hw => id_eval hw)⟩

theorem verified5 : BodyVerified P 5 Captured.body_5 (fun _ => True) := verified leaf5 (cover64 rfl)
theorem verified6 : BodyVerified P 6 Captured.body_6 (fun _ => True) := verified leaf6 (cover64 rfl)
theorem verified7 : BodyVerified P 7 Captured.body_7 (fun _ => True) := verified leaf7 (cover64 rfl)
theorem verified8 : BodyVerified P 8 Captured.body_8 (fun _ => True) := verified leaf8 (cover64 rfl)
theorem verified9 : BodyVerified P 9 Captured.body_9 (fun _ => True) := verified leaf9 (cover64 rfl)
theorem verified10 : BodyVerified P 10 Captured.body_10 (fun _ => True) := verified leaf10 (cover64 rfl)
theorem verified23 : BodyVerified P 23 Captured.body_23 (fun _ => True) :=
  verified leaf23 (cover64 rfl)
theorem verified24 : BodyVerified P 24 Captured.body_24 (fun _ => True) :=
  verified leaf24 (cover64 rfl)
theorem verified25 : BodyVerified P 25 Captured.body_25 (fun _ => True) :=
  verified leaf25 (cover64 rfl)
theorem verified26 : BodyVerified P 26 Captured.body_26 (fun _ => True) :=
  verified leaf26 (cover64 rfl)
theorem verified27 : BodyVerified P 27 Captured.body_27 (fun _ => True) :=
  verified leaf27 (cover64 rfl)

end Proof.ValueRead
