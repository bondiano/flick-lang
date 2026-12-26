//! Pure-Rust LLVM IR emitter for validated VM [`IntLoopPlan`] loops (#2539).
//!
//! Strictly `#![forbid(unsafe_code)]` and zero LLVM crate dependencies.
//! Emits portable LLVM IR targeting `wasm32-unknown-unknown` or
//! `x86_64-unknown-linux-gnu` with exact Flick wrapping/guarded `i32` semantics
//! (`docs/backends/numeric-policy.md`), fuel budget checks, and forced-trap
//! bailouts.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::fmt::Write as _;

use flick_core::numeric::Arith;

use crate::opcode::BitOp;

use super::MAX_INPUTS;
use super::plan::{BodyStep, Comparison, Condition, Expr, IntLoopPlan};
use super::wasm::{STATUS_FUEL_BAILOUT, STATUS_OK};

/// Target profile for LLVM IR emitted from a VM [`IntLoopPlan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LlvmLoopTarget {
    Wasm32,
    LinuxX86_64,
}

impl LlvmLoopTarget {
    const fn triple(self) -> &'static str {
        match self {
            Self::Wasm32 => "wasm32-unknown-unknown",
            Self::LinuxX86_64 => "x86_64-unknown-linux-gnu",
        }
    }

    const fn datalayout(self) -> &'static str {
        match self {
            Self::Wasm32 => "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20",
            Self::LinuxX86_64 => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
        }
    }
}

/// Emits complete, verifiable LLVM IR for `plan` exporting `flick_vm_loop_run`.
///
/// Signature:
/// `define i32 @flick_vm_loop_run(ptr %vals, ptr %budget_ptr, i32 %force_trap)`
///
/// - `%vals`: pointer to `[8 x i32]` in/out loop registers.
/// - `%budget_ptr`: pointer to `i64` in/out remaining iteration budget.
/// - `%force_trap`: non-zero executes `unreachable` (Wasm trap) for bailout tests.
/// - Returns `STATUS_OK (0)` on normal completion or `STATUS_FUEL_BAILOUT (1)`.
#[must_use]
pub(crate) fn emit_loop_llvm_ir(plan: &IntLoopPlan, target: LlvmLoopTarget) -> String {
    let mut emitter = Emitter {
        out: String::with_capacity(2048),
        next_ssa: 0,
        next_lbl: 0,
    };
    let _ = writeln!(emitter.out, "; Flick VM hot integer loop LLVM IR (#2539)");
    let _ = writeln!(
        emitter.out,
        "target datalayout = \"{}\"",
        target.datalayout()
    );
    let _ = writeln!(emitter.out, "target triple = \"{}\"", target.triple());
    let _ = writeln!(emitter.out, "declare void @llvm.trap()");
    let _ = writeln!(emitter.out);
    let _ = writeln!(
        emitter.out,
        "define i32 @flick_vm_loop_run(ptr %vals, ptr %budget_ptr, i32 %force_trap) {{"
    );
    let _ = writeln!(emitter.out, "entry:");
    for i in 0..MAX_INPUTS {
        let _ = writeln!(emitter.out, "  %slot.{i} = alloca i32, align 4");
        let _ = writeln!(
            emitter.out,
            "  %gep.in.{i} = getelementptr inbounds i32, ptr %vals, i32 {i}"
        );
        let _ = writeln!(
            emitter.out,
            "  %init.{i} = load i32, ptr %gep.in.{i}, align 4"
        );
        let _ = writeln!(emitter.out, "  store i32 %init.{i}, ptr %slot.{i}, align 4");
    }
    let _ = writeln!(emitter.out, "  %rem.slot = alloca i64, align 8");
    let _ = writeln!(
        emitter.out,
        "  %budget.init = load i64, ptr %budget_ptr, align 8"
    );
    let _ = writeln!(
        emitter.out,
        "  store i64 %budget.init, ptr %rem.slot, align 8"
    );
    let _ = writeln!(emitter.out, "  %trap.cmp = icmp ne i32 %force_trap, 0");
    let _ = writeln!(
        emitter.out,
        "  br i1 %trap.cmp, label %trap.bb, label %loop.hdr"
    );

    let _ = writeln!(emitter.out, "trap.bb:");
    let _ = writeln!(emitter.out, "  call void @llvm.trap()");
    let _ = writeln!(emitter.out, "  unreachable");

    let _ = writeln!(emitter.out, "loop.hdr:");
    let cond = emitter.emit_condition(&plan.condition);
    let _ = writeln!(
        emitter.out,
        "  br i1 {cond}, label %budget.chk, label %exit.ok"
    );

    let _ = writeln!(emitter.out, "budget.chk:");
    let cur_rem = emitter.fresh_ssa();
    let _ = writeln!(
        emitter.out,
        "  {cur_rem} = load i64, ptr %rem.slot, align 8"
    );
    let has_budget = emitter.fresh_ssa();
    let _ = writeln!(emitter.out, "  {has_budget} = icmp sgt i64 {cur_rem}, 0");
    let _ = writeln!(
        emitter.out,
        "  br i1 {has_budget}, label %loop.body, label %exit.fuel"
    );

    let _ = writeln!(emitter.out, "loop.body:");
    let next_rem = emitter.fresh_ssa();
    let _ = writeln!(emitter.out, "  {next_rem} = sub i64 {cur_rem}, 1");
    let _ = writeln!(
        emitter.out,
        "  store i64 {next_rem}, ptr %rem.slot, align 8"
    );
    emitter.emit_steps(&plan.steps);
    let _ = writeln!(emitter.out, "  br label %loop.hdr");

    emitter.emit_exit_block("exit.ok", STATUS_OK);
    emitter.emit_exit_block("exit.fuel", STATUS_FUEL_BAILOUT);
    let _ = writeln!(emitter.out, "}}");
    emitter.out
}

struct Emitter {
    out: String,
    next_ssa: usize,
    next_lbl: usize,
}

impl Emitter {
    fn fresh_ssa(&mut self) -> String {
        let id = self.next_ssa;
        self.next_ssa += 1;
        format!("%t{id}")
    }

    fn fresh_lbl(&mut self, prefix: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl += 1;
        format!("{prefix}.{id}")
    }

    fn emit_exit_block(&mut self, label: &str, status: i32) {
        let _ = writeln!(self.out, "{label}:");
        for i in 0..MAX_INPUTS {
            let v = self.fresh_ssa();
            let p = self.fresh_ssa();
            let _ = writeln!(self.out, "  {v} = load i32, ptr %slot.{i}, align 4");
            let _ = writeln!(
                self.out,
                "  {p} = getelementptr inbounds i32, ptr %vals, i32 {i}"
            );
            let _ = writeln!(self.out, "  store i32 {v}, ptr {p}, align 4");
        }
        let rem = self.fresh_ssa();
        let _ = writeln!(self.out, "  {rem} = load i64, ptr %rem.slot, align 8");
        let _ = writeln!(self.out, "  store i64 {rem}, ptr %budget_ptr, align 8");
        let _ = writeln!(self.out, "  ret i32 {status}");
    }

    fn emit_steps(&mut self, steps: &[BodyStep]) {
        for step in steps {
            match step {
                BodyStep::Update(u) => {
                    let v = self.emit_expr(&u.value);
                    let _ = writeln!(self.out, "  store i32 {v}, ptr %slot.{}, align 4", u.cell);
                }
                BodyStep::If {
                    condition,
                    then_steps,
                    else_steps,
                } => {
                    let cond = self.emit_condition(condition);
                    let then_bb = self.fresh_lbl("if.then");
                    let else_bb = self.fresh_lbl("if.else");
                    let join_bb = self.fresh_lbl("if.join");
                    let _ = writeln!(
                        self.out,
                        "  br i1 {cond}, label %{then_bb}, label %{else_bb}"
                    );
                    let _ = writeln!(self.out, "{then_bb}:");
                    self.emit_steps(then_steps);
                    let _ = writeln!(self.out, "  br label %{join_bb}");
                    let _ = writeln!(self.out, "{else_bb}:");
                    self.emit_steps(else_steps);
                    let _ = writeln!(self.out, "  br label %{join_bb}");
                    let _ = writeln!(self.out, "{join_bb}:");
                }
            }
        }
    }

    fn emit_condition(&mut self, cond: &Condition) -> String {
        let lhs = self.emit_expr(&cond.left);
        let rhs = self.emit_expr(&cond.right);
        let pred = match cond.op {
            Comparison::Lt => "slt",
            Comparison::Le => "sle",
            Comparison::Gt => "sgt",
            Comparison::Ge => "sge",
            Comparison::Eq => "eq",
            Comparison::Ne => "ne",
        };
        let res = self.fresh_ssa();
        let _ = writeln!(self.out, "  {res} = icmp {pred} i32 {lhs}, {rhs}");
        res
    }

    fn emit_expr(&mut self, expr: &Expr) -> String {
        match expr {
            Expr::Constant(n) => n.to_string(),
            Expr::Input(idx) => {
                let res = self.fresh_ssa();
                let _ = writeln!(self.out, "  {res} = load i32, ptr %slot.{idx}, align 4");
                res
            }
            Expr::Neg(inner) => {
                let v = self.emit_expr(inner);
                let res = self.fresh_ssa();
                let _ = writeln!(self.out, "  {res} = sub i32 0, {v}");
                res
            }
            Expr::BitNot(inner) => {
                let v = self.emit_expr(inner);
                let res = self.fresh_ssa();
                let _ = writeln!(self.out, "  {res} = xor i32 {v}, -1");
                res
            }
            Expr::Select {
                condition,
                then_val,
                else_val,
            } => {
                let c = self.emit_condition(condition);
                let t = self.emit_expr(then_val);
                let e = self.emit_expr(else_val);
                let res = self.fresh_ssa();
                let _ = writeln!(self.out, "  {res} = select i1 {c}, i32 {t}, i32 {e}");
                res
            }
            Expr::Binary(arith, pair) => {
                let lhs = self.emit_expr(&pair.0);
                let rhs = self.emit_expr(&pair.1);
                match arith {
                    Arith::Add => self.emit_simple_binop("add", &lhs, &rhs),
                    Arith::Sub => self.emit_simple_binop("sub", &lhs, &rhs),
                    Arith::Mul => self.emit_simple_binop("mul", &lhs, &rhs),
                    Arith::Div => self.emit_guarded_div_rem(&lhs, &rhs, false),
                    Arith::Rem => self.emit_guarded_div_rem(&lhs, &rhs, true),
                    Arith::Pow => self.emit_int_pow(&lhs, &rhs),
                }
            }
            Expr::BitBinary(op, pair) => {
                let lhs = self.emit_expr(&pair.0);
                let rhs = self.emit_expr(&pair.1);
                match op {
                    BitOp::BitAnd | BitOp::Int64BitAnd => self.emit_simple_binop("and", &lhs, &rhs),
                    BitOp::BitOr | BitOp::Int64BitOr => self.emit_simple_binop("or", &lhs, &rhs),
                    BitOp::BitXor | BitOp::Int64BitXor => self.emit_simple_binop("xor", &lhs, &rhs),
                    BitOp::ShiftLeft | BitOp::Int64ShiftLeft => {
                        let mask = self.emit_simple_binop("and", &rhs, "31");
                        self.emit_simple_binop("shl", &lhs, &mask)
                    }
                    BitOp::ShiftRight | BitOp::Int64ShiftRight => {
                        let mask = self.emit_simple_binop("and", &rhs, "31");
                        self.emit_simple_binop("ashr", &lhs, &mask)
                    }
                    BitOp::ShiftRightUnsigned | BitOp::Int64ShiftRightUnsigned => {
                        let mask = self.emit_simple_binop("and", &rhs, "31");
                        self.emit_simple_binop("lshr", &lhs, &mask)
                    }
                    BitOp::BitNot | BitOp::Int64BitNot => self.emit_simple_binop("xor", &lhs, "-1"),
                }
            }
        }
    }

    fn emit_simple_binop(&mut self, op: &str, lhs: &str, rhs: &str) -> String {
        let res = self.fresh_ssa();
        let _ = writeln!(self.out, "  {res} = {op} i32 {lhs}, {rhs}");
        res
    }

    /// Guarded signed division/remainder matching `docs/backends/numeric-policy.md`:
    /// `x / 0 == 0`, `x % 0 == 0`, `INT_MIN / -1 == INT_MIN`, `INT_MIN % -1 == 0`.
    fn emit_guarded_div_rem(&mut self, lhs: &str, rhs: &str, is_rem: bool) -> String {
        let is_zero = self.fresh_ssa();
        let is_min = self.fresh_ssa();
        let is_neg1 = self.fresh_ssa();
        let is_ovf = self.fresh_ssa();
        let safe_bb = self.fresh_lbl("div.safe");
        let ovf_chk_bb = self.fresh_lbl("div.ovfchk");
        let zero_bb = self.fresh_lbl("div.zero");
        let ovf_bb = self.fresh_lbl("div.ovf");
        let join_bb = self.fresh_lbl("div.join");

        let _ = writeln!(self.out, "  {is_zero} = icmp eq i32 {rhs}, 0");
        let _ = writeln!(
            self.out,
            "  br i1 {is_zero}, label %{zero_bb}, label %{ovf_chk_bb}"
        );

        let _ = writeln!(self.out, "{ovf_chk_bb}:");
        let _ = writeln!(self.out, "  {is_min} = icmp eq i32 {lhs}, -2147483648");
        let _ = writeln!(self.out, "  {is_neg1} = icmp eq i32 {rhs}, -1");
        let _ = writeln!(self.out, "  {is_ovf} = and i1 {is_min}, {is_neg1}");
        let _ = writeln!(
            self.out,
            "  br i1 {is_ovf}, label %{ovf_bb}, label %{safe_bb}"
        );

        let _ = writeln!(self.out, "{zero_bb}:");
        let _ = writeln!(self.out, "  br label %{join_bb}");

        let _ = writeln!(self.out, "{ovf_bb}:");
        let _ = writeln!(self.out, "  br label %{join_bb}");

        let _ = writeln!(self.out, "{safe_bb}:");
        let op = if is_rem { "srem" } else { "sdiv" };
        let q = self.fresh_ssa();
        let _ = writeln!(self.out, "  {q} = {op} i32 {lhs}, {rhs}");
        let _ = writeln!(self.out, "  br label %{join_bb}");

        let _ = writeln!(self.out, "{join_bb}:");
        let ovf_val = if is_rem { "0" } else { "-2147483648" };
        let res = self.fresh_ssa();
        let _ = writeln!(
            self.out,
            "  {res} = phi i32 [ 0, %{zero_bb} ], [ {ovf_val}, %{ovf_bb} ], [ {q}, %{safe_bb} ]"
        );
        res
    }

    fn emit_int_pow(&mut self, base: &str, exp: &str) -> String {
        let neg = self.fresh_ssa();
        let neg_bb = self.fresh_lbl("pow.neg");
        let loop_pre = self.fresh_lbl("pow.pre");
        let loop_bb = self.fresh_lbl("pow.loop");
        let step_bb = self.fresh_lbl("pow.step");
        let done_bb = self.fresh_lbl("pow.done");
        let _ = writeln!(self.out, "  {neg} = icmp slt i32 {exp}, 0");
        let _ = writeln!(
            self.out,
            "  br i1 {neg}, label %{neg_bb}, label %{loop_pre}"
        );
        let _ = writeln!(self.out, "{neg_bb}:");
        let _ = writeln!(self.out, "  br label %{done_bb}");
        let _ = writeln!(self.out, "{loop_pre}:");
        let _ = writeln!(self.out, "  br label %{loop_bb}");
        let _ = writeln!(self.out, "{loop_bb}:");
        let acc = self.fresh_ssa();
        let cur_b = self.fresh_ssa();
        let cur_e = self.fresh_ssa();
        let next_acc = self.fresh_ssa();
        let next_b = self.fresh_ssa();
        let next_e = self.fresh_ssa();
        let _ = writeln!(
            self.out,
            "  {acc} = phi i32 [ 1, %{loop_pre} ], [ {next_acc}, %{step_bb} ]"
        );
        let _ = writeln!(
            self.out,
            "  {cur_b} = phi i32 [ {base}, %{loop_pre} ], [ {next_b}, %{step_bb} ]"
        );
        let _ = writeln!(
            self.out,
            "  {cur_e} = phi i32 [ {exp}, %{loop_pre} ], [ {next_e}, %{step_bb} ]"
        );
        let zero = self.fresh_ssa();
        let _ = writeln!(self.out, "  {zero} = icmp eq i32 {cur_e}, 0");
        let _ = writeln!(
            self.out,
            "  br i1 {zero}, label %{done_bb}, label %{step_bb}"
        );
        let _ = writeln!(self.out, "{step_bb}:");
        let low = self.fresh_ssa();
        let is_odd = self.fresh_ssa();
        let mul_acc = self.fresh_ssa();
        let _ = writeln!(self.out, "  {low} = and i32 {cur_e}, 1");
        let _ = writeln!(self.out, "  {is_odd} = icmp ne i32 {low}, 0");
        let _ = writeln!(self.out, "  {mul_acc} = mul i32 {acc}, {cur_b}");
        let _ = writeln!(
            self.out,
            "  {next_acc} = select i1 {is_odd}, i32 {mul_acc}, i32 {acc}"
        );
        let _ = writeln!(self.out, "  {next_b} = mul i32 {cur_b}, {cur_b}");
        let _ = writeln!(self.out, "  {next_e} = lshr i32 {cur_e}, 1");
        let _ = writeln!(self.out, "  br label %{loop_bb}");
        let _ = writeln!(self.out, "{done_bb}:");
        let res = self.fresh_ssa();
        let _ = writeln!(
            self.out,
            "  {res} = phi i32 [ 0, %{neg_bb} ], [ {acc}, %{loop_bb} ]"
        );
        res
    }
}
