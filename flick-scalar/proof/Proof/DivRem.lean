prelude
import Init.Omega
import Init.Data.Int.DivMod.Lemmas
import Captured
import Spec
import Proof.Eval
import Proof.Common
import Proof.Numeric
import Proof.Step
import Proof.DivValue

/-! `Int` division and remainder follow the numeric policy. Both bodies divide
only after their guards rule out a zero divisor and `MIN / -1`, so their runs
are stepped by hand where symbolic runs stop: at the branches on the guards, at
the compiler's `assert`s and at `/` and `%`. -/

namespace Proof.DivRem

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.InitLemmas Proof.Eval Proof.Common Proof.Numeric Proof.Step Proof.DivValue

/-! ## `int_div` -/

namespace Div

abbrev body := Captured.body_3

/-! Where the symbolic segments stop: `s1` and `s2` branch on `b == 0` and
`b == -1`, `s3` and `s5` assert `b != 0` and `!(b == -1 & a == MIN)`, and `s6`
divides (`s6v` with the operands read, `s7` after the step). -/

noncomputable def s0 := symEntry body args
noncomputable def s1 := stepOf (symRunSteps body 4 s0) s0
noncomputable def s2 := stepOf (symRunSteps body 6 (setSlot s1 3 (lit false))) (setSlot s1 3 (lit false))
noncomputable def s3 := stepOf (symRunSteps body 7 (setSlot s2 5 (lit false))) (setSlot s2 5 (lit false))
noncomputable def s4 : SymState :=
  { block := 5, stmt := 0, slots := (setSlot s3 12 (lit false)).slots.set 12 (.immediate none) }
noncomputable def s5 := stepOf (symRunSteps body 3 s4) s4
noncomputable def s6 : SymState :=
  { block := 6, stmt := 0, slots := (setSlot s5 15 (lit false)).slots.set 15 (.immediate none) }
noncomputable def s6v (a b : Int) : SymState :=
  setSlot (setSlot s6 10 (.immediate (some (.conc (Spec.i32 a))))) 11
    (.immediate (some (.conc (Spec.i32 b))))
noncomputable def s7 (a b : Int) (q : Val) : SymState :=
  { block := 6, stmt := 1,
    slots := (((s6v a b).slots.set 10 (.immediate none)).set 11 (.immediate none)).set 0
      (.immediate (some (.conc q))) }

/-- `(0 - a as i64) as i32`. -/
abbrev negA : SymVal :=
  .scalar (.cast .i32 true (.binOp .sub (.lit ⟨.i64, true, BitVec.ofNat 128 0⟩)
    (.cast .i64 true (.var 0 .i32 true))))

theorem step1 : symRunSteps body 4 s0 = .step s1 := rfl
theorem slot1 : s1.slots[3]? = some (.immediate (some (.bool (onB 0)))) := rfl
theorem ret_zero : symRunSteps body 6 (setSlot s1 3 (lit true)) = .ret (.conc (Spec.i32 0)) := rfl
theorem step2 : symRunSteps body 6 (setSlot s1 3 (lit false)) = .step s2 := rfl
theorem slot2 : s2.slots[5]? = some (.immediate (some (.bool (onB (-1))))) := rfl
theorem ret_neg : symRunSteps body 17 (setSlot s2 5 (lit true)) = .ret negA := rfl
theorem step3 : symRunSteps body 7 (setSlot s2 5 (lit false)) = .step s3 := rfl
theorem slot3 : s3.slots[12]? = some (.immediate (some (.bool (onB 0)))) := rfl
theorem assert1 (env : SymEnv) :
    evalStep (bodyProg body) 0 ((setSlot s3 12 (lit false)).toState env) = .step (s4.toState env) :=
  rfl
theorem step4 : symRunSteps body 3 s4 = .step s5 := rfl
theorem slot5 : s5.slots[15]? = some (.immediate (some (.bool overflow))) := rfl
theorem assert2 (env : SymEnv) :
    evalStep (bodyProg body) 0 ((setSlot s5 15 (lit false)).toState env) = .step (s6.toState env) :=
  rfl
theorem slot6a : s6.slots[10]? = some (.immediate (some (.scalar (.var 0 .i32 true)))) := rfl
theorem slot6b (a : Int) :
    (setSlot s6 10 (.immediate (some (.conc (Spec.i32 a))))).slots[11]? =
      some (.immediate (some (.scalar (.var 1 .i32 true)))) := rfl
theorem div_step (env : SymEnv) (a b : Int) (q : Val)
    (hq : evalBinOp .div (Spec.i32 a) (Spec.i32 b) = .ok q) (hc : checkVal q (.int .i32 true) = true) :
    evalStep (bodyProg body) 0 ((s6v a b).toState env) = .step ((s7 a b q).toState env) := by
  -- elaborated before meeting the goal, so that the `rfl`s fix the frame first
  have h := step_assign (body := body) (s := (s6v a b).toState env) rfl rfl rfl rfl rfl rfl rfl
    (evalRvalue_binaryOp rfl rfl hq) (writePlace_immediate hc rfl rfl)
  exact h
theorem ret_div (a b : Int) (q : Val) : symRunSteps body 7 (s7 a b q) = .ret (.conc q) := rfl

theorem neg_value {a b : Int} (ha : Spec.IsI32 a) (h1 : b = -1) :
    negA.eval (env a b) = Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b) := by
  have h := ha
  unfold Spec.IsI32 at h
  have l0 : (SymScalar.lit ⟨.i64, true, BitVec.ofNat 128 0⟩).eval (env a b) =
      ⟨.i64, true, truncateBits .i64 (bvOfInt 128 0)⟩ := rfl
  have c64 : (SymScalar.cast .i64 true (.var 0 .i32 true)).eval (env a b) =
      ⟨.i64, true, truncateBits .i64 (bvOfInt 128 a)⟩ :=
    eval_cast (var32 (env := env a b) (i := 0) (v := a) rfl)
      (by rw [cast_signed, decode32 ha])
  have sub : (SymScalar.binOp .sub (.lit ⟨.i64, true, BitVec.ofNat 128 0⟩)
      (.cast .i64 true (.var 0 .i32 true))).eval (env a b) =
        ⟨.i64, true, truncateBits .i64 (bvOfInt 128 (0 - a))⟩ :=
    eval_binOp l0 c64 (by
      rw [evalBinOpComp_eq, evalBinOp_sub_eq, decode64 (by decide) (by decide),
        decode64 (by omega) (by omega)])
  show Val.scalar ((SymScalar.cast .i32 true _).eval (env a b)) = _
  rw [eval_cast sub (by rw [cast_signed, decode64 (by omega) (by omega)]), i32_bits, h1,
    Flick.FixedWidth.safeDiv, ite_eq_right (by decide), Int.tdiv_neg, Int.tdiv_one, Int.zero_sub]

/-! `int_div` returns `safeDiv` on every pair of `Int`s. -/

theorem by_zero (a b : Int) (hb : Spec.IsI32 b) (h0 : b = 0) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b)) := by
  refine ⟨4 + 6, runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 (onB_true (k := 0) hb isI32 h0) ?_
  exact run_ret ret_zero (zero_value a b h0)

theorem by_neg_one (a b : Int) (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b = -1) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b)) := by
  refine ⟨4 + (6 + 17), runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 (onB_false hb isI32 h0) (run_sym step2 ?_)
  refine refine_bool slot2 (onB_true (k := -1) hb isI32 h1) ?_
  exact run_ret ret_neg (neg_value ha h1)

theorem by_other (a b : Int) (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b ≠ -1) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b)) := by
  have n0 := onB_false (a := a) hb isI32 h0
  have n1 := onB_false (a := a) hb isI32 h1
  refine ⟨4 + (6 + (7 + ((3 + ((7 + 1) + 1)) + 1))), runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 n0 (run_sym step2 ?_)
  refine refine_bool slot2 n1 (run_sym step3 ?_)
  refine refine_bool slot3 n0 (run_step (assert1 _) (run_sym step4 ?_))
  refine refine_bool slot5 (and_false_left n1) (run_step (assert2 _) ?_)
  refine refine_val slot6a (arg_val (env := env a b) (i := 0) (v := a) rfl) (refine_val (slot6b a) (arg_val (env := env a b) (i := 1) (v := b) rfl) ?_)
  exact run_step (div_step _ a b _ (div_value ha hb h0 h1) (checkVal_i32 _))
    (run_ret (ret_div a b _) rfl)

theorem runs (a b : Int) (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeDiv 32 true a b)) :=
  if h0 : b = 0 then by_zero a b hb h0
  else if h1 : b = -1 then by_neg_one a b ha hb h0 h1
  else by_other a b ha hb h0 h1

end Div

/-! ## `int_rem` -/

namespace Rem

abbrev body := Captured.body_4

/-! The stops of `int_div`, with the remainder taken at `s6`. -/

noncomputable def s0 := symEntry body args
noncomputable def s1 := stepOf (symRunSteps body 4 s0) s0
noncomputable def s2 := stepOf (symRunSteps body 6 (setSlot s1 3 (lit false))) (setSlot s1 3 (lit false))
noncomputable def s3 := stepOf (symRunSteps body 7 (setSlot s2 5 (lit false))) (setSlot s2 5 (lit false))
noncomputable def s4 : SymState :=
  { block := 6, stmt := 0, slots := (setSlot s3 9 (lit false)).slots.set 9 (.immediate none) }
noncomputable def s5 := stepOf (symRunSteps body 3 s4) s4
noncomputable def s6 : SymState :=
  { block := 7, stmt := 0, slots := (setSlot s5 12 (lit false)).slots.set 12 (.immediate none) }
noncomputable def s6v (a b : Int) : SymState :=
  setSlot (setSlot s6 7 (.immediate (some (.conc (Spec.i32 a))))) 8
    (.immediate (some (.conc (Spec.i32 b))))
noncomputable def s7 (a b : Int) (q : Val) : SymState :=
  { block := 7, stmt := 1,
    slots := (((s6v a b).slots.set 7 (.immediate none)).set 8 (.immediate none)).set 0
      (.immediate (some (.conc q))) }

theorem step1 : symRunSteps body 4 s0 = .step s1 := rfl
theorem slot1 : s1.slots[3]? = some (.immediate (some (.bool (onB 0)))) := rfl
theorem ret_zero : symRunSteps body 8 (setSlot s1 3 (lit true)) = .ret (.conc (Spec.i32 0)) := rfl
theorem step2 : symRunSteps body 6 (setSlot s1 3 (lit false)) = .step s2 := rfl
theorem slot2 : s2.slots[5]? = some (.immediate (some (.bool (onB (-1))))) := rfl
theorem ret_neg : symRunSteps body 8 (setSlot s2 5 (lit true)) = .ret (.conc (Spec.i32 0)) := rfl
theorem step3 : symRunSteps body 7 (setSlot s2 5 (lit false)) = .step s3 := rfl
theorem slot3 : s3.slots[9]? = some (.immediate (some (.bool (onB 0)))) := rfl
theorem assert1 (env : SymEnv) :
    evalStep (bodyProg body) 0 ((setSlot s3 9 (lit false)).toState env) = .step (s4.toState env) :=
  rfl
theorem step4 : symRunSteps body 3 s4 = .step s5 := rfl
theorem slot5 : s5.slots[12]? = some (.immediate (some (.bool overflow))) := rfl
theorem assert2 (env : SymEnv) :
    evalStep (bodyProg body) 0 ((setSlot s5 12 (lit false)).toState env) = .step (s6.toState env) :=
  rfl
theorem slot6a : s6.slots[7]? = some (.immediate (some (.scalar (.var 0 .i32 true)))) := rfl
theorem slot6b (a : Int) :
    (setSlot s6 7 (.immediate (some (.conc (Spec.i32 a))))).slots[8]? =
      some (.immediate (some (.scalar (.var 1 .i32 true)))) := rfl
theorem rem_step (env : SymEnv) (a b : Int) (q : Val)
    (hq : evalBinOp .rem (Spec.i32 a) (Spec.i32 b) = .ok q) (hc : checkVal q (.int .i32 true) = true) :
    evalStep (bodyProg body) 0 ((s6v a b).toState env) = .step ((s7 a b q).toState env) := by
  -- elaborated before meeting the goal, so that the `rfl`s fix the frame first
  have h := step_assign (body := body) (s := (s6v a b).toState env) rfl rfl rfl rfl rfl rfl rfl
    (evalRvalue_binaryOp rfl rfl hq) (writePlace_immediate hc rfl rfl)
  exact h
theorem ret_rem (a b : Int) (q : Val) : symRunSteps body 6 (s7 a b q) = .ret (.conc q) := rfl

/-! `int_rem` returns `safeRem` on every pair of `Int`s. -/

theorem by_zero (a b : Int) (hb : Spec.IsI32 b) (h0 : b = 0) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeRem 32 true a b)) := by
  refine ⟨4 + 8, runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 (onB_true (k := 0) hb isI32 h0) ?_
  exact run_ret ret_zero (zero_rem a b (.inl h0))

theorem by_neg_one (a b : Int) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b = -1) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeRem 32 true a b)) := by
  refine ⟨4 + (6 + 8), runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 (onB_false hb isI32 h0) (run_sym step2 ?_)
  refine refine_bool slot2 (onB_true (k := -1) hb isI32 h1) ?_
  exact run_ret ret_neg (zero_rem a b (.inr h1))

theorem by_other (a b : Int) (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) (h0 : b ≠ 0) (h1 : b ≠ -1) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeRem 32 true a b)) := by
  have n0 := onB_false (a := a) hb isI32 h0
  have n1 := onB_false (a := a) hb isI32 h1
  refine ⟨4 + (6 + (7 + ((3 + ((6 + 1) + 1)) + 1))), runs_of (args_eval a b) (run_sym step1 ?_)⟩
  refine refine_bool slot1 n0 (run_sym step2 ?_)
  refine refine_bool slot2 n1 (run_sym step3 ?_)
  refine refine_bool slot3 n0 (run_step (assert1 _) (run_sym step4 ?_))
  refine refine_bool slot5 (and_false_left n1) (run_step (assert2 _) ?_)
  refine refine_val slot6a (arg_val (env := env a b) (i := 0) (v := a) rfl) (refine_val (slot6b a) (arg_val (env := env a b) (i := 1) (v := b) rfl) ?_)
  exact run_step (rem_step _ a b _ (rem_value ha hb h0 h1) (checkVal_i32 _))
    (run_ret (ret_rem a b _) rfl)

theorem runs (a b : Int) (ha : Spec.IsI32 a) (hb : Spec.IsI32 b) :
    ∃ fuel, Runs body fuel [Spec.i32 a, Spec.i32 b]
      (Spec.i32 (Flick.FixedWidth.safeRem 32 true a b)) :=
  if h0 : b = 0 then by_zero a b hb h0
  else if h1 : b = -1 then by_neg_one a b hb h0 h1
  else by_other a b ha hb h0 h1

end Rem

/-! ## Both bodies -/

theorem ops :
    Spec.IntOp P "rust-path-v1::numeric::int_div" (Flick.FixedWidth.safeDiv 32 true) ∧
    Spec.IntOp P "rust-path-v1::numeric::int_rem" (Flick.FixedWidth.safeRem 32 true) :=
  ⟨fun a b ha hb => returns (defId := 3) rfl rfl rfl (valid rfl a b) rfl (Div.runs a b ha hb),
   fun a b ha hb => returns (defId := 4) rfl rfl rfl (valid rfl a b) rfl (Rem.runs a b ha hb)⟩

theorem verified3 : BodyVerified P 3 Captured.body_3 (fun _ => True) :=
  verified_of_runs rfl rfl rfl fun vals hv =>
    let ⟨a, b, ha, hb, e⟩ := vals_of rfl vals hv
    let ⟨fuel, h⟩ := Div.runs a b ha hb
    ⟨fuel, _, e ▸ h⟩

theorem verified4 : BodyVerified P 4 Captured.body_4 (fun _ => True) :=
  verified_of_runs rfl rfl rfl fun vals hv =>
    let ⟨a, b, ha, hb, e⟩ := vals_of rfl vals hv
    let ⟨fuel, h⟩ := Rem.runs a b ha hb
    ⟨fuel, _, e ▸ h⟩

end Proof.DivRem
