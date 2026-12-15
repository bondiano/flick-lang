//! Core WebAssembly encoding and `wasmparser` validation for native integer loops.

#![cfg(feature = "wasm-region-emit")]

use std::iter;

use flick_core::numeric::Arith;
use wasm_encoder::{
    BlockType, CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
    Module, TypeSection, ValType,
};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::Validator;

use crate::opcode::BitOp;

use super::MAX_INPUTS;
use super::period::{PeriodicRemainder, literal_remainder};
use super::plan::{BodyStep, Comparison, Condition, Expr, IntLoopPlan};

/// Normal completion status returned from the compiled loop function.
pub(super) const STATUS_OK: i32 = 0;

/// Bailout status returned when the iteration fuel budget is exhausted mid-loop.
pub(super) const STATUS_FUEL_BAILOUT: i32 = 1;

const MAX_INPUTS_U32: u32 = 8;
const BUDGET_LOCAL: u32 = MAX_INPUTS_U32;
const TRAP_FLAG_LOCAL: u32 = MAX_INPUTS_U32 + 1;
const STATUS_LOCAL: u32 = MAX_INPUTS_U32 + 2;
const SCRATCH_LEFT: u32 = MAX_INPUTS_U32 + 3;
const SCRATCH_RIGHT: u32 = MAX_INPUTS_U32 + 4;
const PEEL_LOCAL: u32 = MAX_INPUTS_U32 + 5;

const _: () = assert!(MAX_INPUTS == MAX_INPUTS_U32 as usize);

/// Encodes `plan` as a validated core WebAssembly module exporting `"run"`.
///
/// The exported `"run"` function accepts `(v0..v7: i32, budget: i64, trap_flag: i32)`
/// and returns `(status: i32, v0..v7: i32, remaining_budget: i64)`.
#[cfg_attr(
    not(all(feature = "native-regions", not(target_arch = "wasm32"))),
    expect(
        clippy::unnecessary_wraps,
        reason = "returns Result for wasmparser validation on native-regions"
    )
)]
pub(super) fn encode_and_validate(plan: &IntLoopPlan) -> Result<Vec<u8>, String> {
    let bytes = encode(plan);
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    Validator::new()
        .validate_all(&bytes)
        .map_err(|err| format!("generated native loop wasm failed validation: {err}"))?;
    Ok(bytes)
}

fn encode(plan: &IntLoopPlan) -> Vec<u8> {
    let mut param_types = [ValType::I32; MAX_INPUTS + 2];
    param_types[MAX_INPUTS] = ValType::I64;
    param_types[MAX_INPUTS + 1] = ValType::I32;

    let mut result_types = [ValType::I32; MAX_INPUTS + 2];
    result_types[MAX_INPUTS + 1] = ValType::I64;

    let mut types = TypeSection::new();
    types.ty().function(param_types, result_types);

    let mut functions = FunctionSection::new();
    functions.function(0);

    let mut exports = ExportSection::new();
    exports.export("run", ExportKind::Func, 0);

    let remainder = PeriodicRemainder::for_loop(plan);
    let extra_i32_locals = 3 + u32::from(remainder.is_some());
    let mut body = Function::new([(extra_i32_locals, ValType::I32)]);

    // Optional forced-trap hook for bailout testing.
    body.instruction(&Instruction::LocalGet(TRAP_FLAG_LOCAL));
    body.instruction(&Instruction::If(BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);

    // Outer exit block: both normal exit (STATUS_OK) and fuel bailout jump here.
    body.instruction(&Instruction::Block(BlockType::Empty));
    if let Some(remainder) = remainder {
        emit_periodic_loop(&mut body, plan, remainder);
    } else {
        emit_plain_loop(&mut body, plan);
    }
    body.instruction(&Instruction::End);

    body.instruction(&Instruction::LocalGet(STATUS_LOCAL));
    for index in 0..MAX_INPUTS_U32 {
        body.instruction(&Instruction::LocalGet(index));
    }
    body.instruction(&Instruction::LocalGet(BUDGET_LOCAL));
    body.instruction(&Instruction::End);

    let mut code = CodeSection::new();
    code.function(&body);

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    module.finish()
}

fn emit_plain_loop(body: &mut Function, plan: &IntLoopPlan) {
    body.instruction(&Instruction::Loop(BlockType::Empty));
    emit_conditional_exit(body, &plan.condition, 1);
    emit_budget_check_and_sub(body, 1, 2);
    emit_updates(body, plan, None);
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End);
}

fn emit_periodic_loop(body: &mut Function, plan: &IntLoopPlan, remainder: PeriodicRemainder) {
    let counter_local = local_index(remainder.counter);
    emit_conditional_exit(body, &plan.condition, 0);

    // After verifying counter > 0, peeling `counter % period` iterations lands on a multiple.
    body.instruction(&Instruction::LocalGet(counter_local));
    body.instruction(&Instruction::I32Const(remainder.period));
    body.instruction(&Instruction::I32RemU);
    body.instruction(&Instruction::LocalSet(PEEL_LOCAL));

    body.instruction(&Instruction::Block(BlockType::Empty));
    body.instruction(&Instruction::Loop(BlockType::Empty));
    body.instruction(&Instruction::LocalGet(PEEL_LOCAL));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::BrIf(1));
    emit_budget_check_and_sub(body, 1, 3);
    emit_updates(
        body,
        plan,
        Some((remainder, &Instruction::LocalGet(PEEL_LOCAL))),
    );
    body.instruction(&Instruction::LocalGet(PEEL_LOCAL));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32Sub);
    body.instruction(&Instruction::LocalSet(PEEL_LOCAL));
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);

    // Counter is now >= 0 and divisible by `period`; each full iteration runs `period` steps.
    let period_i64 = i64::from(remainder.period);
    body.instruction(&Instruction::Loop(BlockType::Empty));
    emit_conditional_exit(body, &plan.condition, 1);
    emit_budget_check_and_sub(body, period_i64, 2);
    for residue in iter::once(0).chain((1..remainder.period).rev()) {
        emit_updates(
            body,
            plan,
            Some((remainder, &Instruction::I32Const(residue))),
        );
    }
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End);
}

fn emit_budget_check_and_sub(body: &mut Function, cost: i64, exit_depth_inside_if: u32) {
    body.instruction(&Instruction::LocalGet(BUDGET_LOCAL));
    body.instruction(&Instruction::I64Const(cost));
    body.instruction(&Instruction::I64LtS);
    body.instruction(&Instruction::If(BlockType::Empty));
    body.instruction(&Instruction::I32Const(STATUS_FUEL_BAILOUT));
    body.instruction(&Instruction::LocalSet(STATUS_LOCAL));
    body.instruction(&Instruction::Br(exit_depth_inside_if));
    body.instruction(&Instruction::End);

    body.instruction(&Instruction::LocalGet(BUDGET_LOCAL));
    body.instruction(&Instruction::I64Const(cost));
    body.instruction(&Instruction::I64Sub);
    body.instruction(&Instruction::LocalSet(BUDGET_LOCAL));
}

fn emit_comparison(
    body: &mut Function,
    condition: &Condition,
    remainder: RemainderSubstitution<'_>,
) {
    emit_expr(body, &condition.left, remainder);
    emit_expr(body, &condition.right, remainder);
    body.instruction(&match condition.op {
        Comparison::Eq => Instruction::I32Eq,
        Comparison::Ne => Instruction::I32Ne,
        Comparison::Lt => Instruction::I32LtS,
        Comparison::Le => Instruction::I32LeS,
        Comparison::Gt => Instruction::I32GtS,
        Comparison::Ge => Instruction::I32GeS,
    });
}

fn emit_conditional_exit(body: &mut Function, condition: &Condition, depth: u32) {
    emit_comparison(body, condition, None);
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::BrIf(depth));
}

type RemainderSubstitution<'a> = Option<(PeriodicRemainder, &'a Instruction<'a>)>;

fn emit_updates(body: &mut Function, plan: &IntLoopPlan, remainder: RemainderSubstitution<'_>) {
    emit_steps(body, &plan.steps, remainder);
}

fn emit_steps(body: &mut Function, steps: &[BodyStep], remainder: RemainderSubstitution<'_>) {
    for step in steps {
        match step {
            BodyStep::Update(update) => {
                emit_expr(body, &update.value, remainder);
                body.instruction(&Instruction::LocalSet(local_index(update.cell)));
            }
            BodyStep::If {
                condition,
                then_steps,
                else_steps,
            } => {
                emit_comparison(body, condition, remainder);
                body.instruction(&Instruction::If(BlockType::Empty));
                emit_steps(body, then_steps, remainder);
                if !else_steps.is_empty() {
                    body.instruction(&Instruction::Else);
                    emit_steps(body, else_steps, remainder);
                }
                body.instruction(&Instruction::End);
            }
        }
    }
}

fn emit_expr(body: &mut Function, expr: &Expr, remainder: RemainderSubstitution<'_>) {
    if let Some((induction, value)) = remainder
        && literal_remainder(expr, induction.counter) == Some(induction.period)
    {
        body.instruction(value);
        return;
    }
    match expr {
        Expr::Constant(value) => {
            body.instruction(&Instruction::I32Const(*value));
        }
        Expr::Input(index) => {
            body.instruction(&Instruction::LocalGet(local_index(*index)));
        }
        Expr::Neg(value) => {
            body.instruction(&Instruction::I32Const(0));
            emit_expr(body, value, remainder);
            body.instruction(&Instruction::I32Sub);
        }
        Expr::BitNot(value) => {
            emit_expr(body, value, remainder);
            body.instruction(&Instruction::I32Const(-1));
            body.instruction(&Instruction::I32Xor);
        }
        Expr::BitBinary(op, operands) => {
            emit_expr(body, &operands.0, remainder);
            emit_expr(body, &operands.1, remainder);
            let instr = match op {
                BitOp::BitAnd => Instruction::I32And,
                BitOp::BitOr => Instruction::I32Or,
                BitOp::BitXor => Instruction::I32Xor,
                BitOp::ShiftLeft => Instruction::I32Shl,
                BitOp::ShiftRight => Instruction::I32ShrS,
                BitOp::ShiftRightUnsigned => Instruction::I32ShrU,
                _ => unreachable!("IntLoopPlan only emits binary i32 bitops"),
            };
            body.instruction(&instr);
        }
        Expr::Select {
            condition,
            then_val,
            else_val,
        } => {
            emit_expr(body, then_val, remainder);
            emit_expr(body, else_val, remainder);
            emit_comparison(body, condition, remainder);
            body.instruction(&Instruction::Select);
        }
        Expr::Binary(op, operands) => {
            emit_expr(body, &operands.0, remainder);
            emit_expr(body, &operands.1, remainder);
            match op {
                Arith::Add => {
                    body.instruction(&Instruction::I32Add);
                }
                Arith::Sub => {
                    body.instruction(&Instruction::I32Sub);
                }
                Arith::Mul => {
                    body.instruction(&Instruction::I32Mul);
                }
                Arith::Div | Arith::Rem => emit_guarded_division(body, *op),
                Arith::Pow => unreachable!("loop planner excludes exponentiation"),
            }
        }
    }
}

/// Emits signed `i32` division/remainder matching `docs/backends/numeric-policy.md`:
/// zero divisor yields `0`, `i32::MIN / -1` yields `i32::MIN`, and `i32::MIN % -1` yields `0`.
fn emit_guarded_division(body: &mut Function, op: Arith) {
    // Both operands are already evaluated on the stack before storing into shared scratch locals.
    body.instruction(&Instruction::LocalSet(SCRATCH_RIGHT));
    body.instruction(&Instruction::LocalSet(SCRATCH_LEFT));
    body.instruction(&Instruction::LocalGet(SCRATCH_RIGHT));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::If(BlockType::Result(ValType::I32)));
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::Else);

    body.instruction(&Instruction::LocalGet(SCRATCH_RIGHT));
    body.instruction(&Instruction::I32Const(-1));
    body.instruction(&Instruction::I32Eq);
    body.instruction(&Instruction::If(BlockType::Result(ValType::I32)));
    if op == Arith::Div {
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalGet(SCRATCH_LEFT));
        body.instruction(&Instruction::I32Sub);
    } else {
        body.instruction(&Instruction::I32Const(0));
    }
    body.instruction(&Instruction::Else);
    body.instruction(&Instruction::LocalGet(SCRATCH_LEFT));
    body.instruction(&Instruction::LocalGet(SCRATCH_RIGHT));
    if op == Arith::Div {
        body.instruction(&Instruction::I32DivS);
    } else {
        body.instruction(&Instruction::I32RemS);
    }
    body.instruction(&Instruction::End);

    body.instruction(&Instruction::End);
}

fn local_index(index: usize) -> u32 {
    u32::try_from(index).expect("loop input index within MAX_INPUTS")
}
