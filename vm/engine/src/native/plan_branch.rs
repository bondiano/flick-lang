//! Branching and `match` control-flow analysis for [`IntLoopPlan`] (`#1855`).
//!
//! Recognizes forward-acyclic `Branch`, `CompareBranch`, `MatchBranch`, and
//! `Jump` subgraphs inside integer loop bodies (typically produced after
//! [`crate::opt_join_calls`]), lowering them into structured [`BodyStep::If`]
//! trees and pure `i32` [`Expr::Select`] merges without altering evaluation
//! order or `read_epoch` soundness across conditional cell mutations.

use flick_core::ir::{Lit, Pat};

use crate::opcode::{CompiledFunction, Immediate, Instr};

use super::MAX_INPUTS;
use super::plan::{
    BodyStep, BoolCondition, Builder, Comparison, Condition, Expr, IntLoopPlan, IntValue,
    LoopInput, MAX_INSTRUCTIONS, Phase, Value, bool_to_condition, write_slot,
};
use super::ref_globals::RefGlobals;

pub(super) fn estimate_bound_span(
    condition: &Condition,
    values: &[i32; MAX_INPUTS],
) -> Option<u32> {
    let eval_atom = |expr: &Expr| -> Option<i64> {
        match *expr {
            Expr::Constant(c) => Some(i64::from(c)),
            Expr::Input(idx) => values.get(idx).map(|&v| i64::from(v)),
            _ => None,
        }
    };
    let l = eval_atom(&condition.left)?;
    let r = eval_atom(&condition.right)?;
    let span = match condition.op {
        Comparison::Lt => (r - l).max(0),
        Comparison::Le => (r - l + 1).max(0),
        Comparison::Gt => (l - r).max(0),
        Comparison::Ge => (l - r + 1).max(0),
        Comparison::Ne => (r - l).abs(),
        Comparison::Eq => return None,
    };
    Some(u32::try_from(span).unwrap_or(u32::MAX))
}

pub(super) fn analyze_plan(
    function: &CompiledFunction,
    ref_globals: &RefGlobals,
) -> Option<IntLoopPlan> {
    if function.params.len() > MAX_INPUTS || function.instructions.len() > MAX_INSTRUCTIONS {
        return None;
    }
    let branch_idx = function
        .instructions
        .iter()
        .position(|instr| matches!(instr, Instr::Branch { .. } | Instr::CompareBranch { .. }))?;
    let (Instr::Branch {
        then_pc, else_pc, ..
    }
    | Instr::CompareBranch {
        then_pc, else_pc, ..
    }) = function.instructions[branch_idx]
    else {
        return None;
    };
    if then_pc != branch_idx + 1 || else_pc <= then_pc || else_pc >= function.instructions.len() {
        return None;
    }
    let exit = function.instructions.get(else_pc..)?;

    let mut builder = Builder::new(function, ref_globals)?;
    for instr in &function.instructions[..branch_idx] {
        builder.step(instr, Phase::Condition)?;
    }
    let condition = match function.instructions[branch_idx] {
        Instr::Branch { condition, .. } => builder.take_valid_condition(condition)?.cond,
        Instr::CompareBranch {
            op, left, right, ..
        } => builder.build_compare(op, left, right)?.cond,
        _ => return None,
    };

    let exit_slots = builder.slots.clone();
    let steps = analyze_body_steps(&function.instructions, then_pc, else_pc, &mut builder)?;
    let exit_loop_id = extract_exit_id(exit, exit_slots)?;
    let iter_cost = u64::try_from(else_pc).unwrap_or(1).max(1);
    Some(IntLoopPlan {
        exit: exit_loop_id,
        inputs: builder.inputs,
        condition,
        steps,
        iter_cost,
    })
}

pub(super) fn analyze_body_steps(
    instructions: &[Instr],
    then_pc: usize,
    else_pc: usize,
    builder: &mut Builder<'_>,
) -> Option<Vec<BodyStep>> {
    let steps = analyze_region(instructions, then_pc, else_pc, true, builder)?;
    if builder.slots.iter().any(Option::is_some) || !contains_update(&steps) {
        return None;
    }
    Some(steps)
}

pub(super) fn extract_exit_id(
    instructions: &[Instr],
    mut slots: Vec<Option<Value>>,
) -> Option<usize> {
    let [
        prefix @ ..,
        Instr::LoopExit {
            id,
            value: Some(unit),
        },
        Instr::Return { .. },
    ] = instructions
    else {
        return None;
    };
    for instr in prefix {
        match *instr {
            Instr::Drop { src } => {
                slots.get_mut(src)?.take()?;
            }
            Instr::Literal {
                dst,
                value: Immediate::Unit,
            } => write_slot(&mut slots, dst, Value::Unit)?,
            _ => return None,
        }
    }
    let exited_unit = matches!(slots.get_mut(*unit)?.take()?, Value::Unit);
    (exited_unit && slots.iter().all(Option::is_none)).then_some(*id)
}

fn contains_update(steps: &[BodyStep]) -> bool {
    steps.iter().any(|step| match step {
        BodyStep::Update(_) => true,
        BodyStep::If {
            then_steps,
            else_steps,
            ..
        } => contains_update(then_steps) || contains_update(else_steps),
    })
}

#[derive(Clone, Copy)]
enum JoinPoint {
    Merge(usize),
    Exit,
}

fn analyze_region(
    instructions: &[Instr],
    mut pc: usize,
    stop_pc: usize,
    may_return: bool,
    builder: &mut Builder<'_>,
) -> Option<Vec<BodyStep>> {
    let mut steps = Vec::new();
    while pc < stop_pc {
        let instr = instructions.get(pc)?;
        match instr {
            Instr::ReturnUnit if may_return => return Some(steps),
            Instr::Return { value } if may_return => {
                return matches!(builder.take(*value)?, Value::Unit).then_some(steps);
            }
            Instr::Jump { target } => {
                if *target <= pc || *target > stop_pc {
                    return None;
                }
                pc = *target;
            }
            Instr::MatchBranch {
                pattern, then_pc, ..
            } if matches!(pattern.as_ref(), Pat::Wild) => {
                if *then_pc <= pc || *then_pc > stop_pc {
                    return None;
                }
                pc = *then_pc;
            }
            Instr::Branch {
                condition,
                then_pc,
                else_pc,
            } => {
                let cond = builder.take_valid_condition(*condition)?.cond;
                match analyze_fork(
                    instructions,
                    pc,
                    stop_pc,
                    may_return,
                    cond,
                    (*then_pc, *else_pc),
                    builder,
                    &mut steps,
                )? {
                    JoinPoint::Merge(next_pc) => pc = next_pc,
                    JoinPoint::Exit => return Some(steps),
                }
            }
            Instr::CompareBranch {
                op,
                left,
                right,
                then_pc,
                else_pc,
            } => {
                let cond = builder.build_compare(*op, *left, *right)?.cond;
                match analyze_fork(
                    instructions,
                    pc,
                    stop_pc,
                    may_return,
                    cond,
                    (*then_pc, *else_pc),
                    builder,
                    &mut steps,
                )? {
                    JoinPoint::Merge(next_pc) => pc = next_pc,
                    JoinPoint::Exit => return Some(steps),
                }
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } => {
                let cond = match_pattern_condition(*object, pattern, builder)?;
                match analyze_fork(
                    instructions,
                    pc,
                    stop_pc,
                    may_return,
                    cond,
                    (*then_pc, *else_pc),
                    builder,
                    &mut steps,
                )? {
                    JoinPoint::Merge(next_pc) => pc = next_pc,
                    JoinPoint::Exit => return Some(steps),
                }
            }
            _ => {
                let update_start = builder.updates.len();
                builder.step(instr, Phase::Body)?;
                for update in builder.updates.drain(update_start..) {
                    steps.push(BodyStep::Update(update));
                }
                pc += 1;
            }
        }
    }
    (!may_return).then_some(steps)
}

#[expect(clippy::too_many_arguments)]
fn analyze_fork(
    instructions: &[Instr],
    branch_pc: usize,
    stop_pc: usize,
    may_return: bool,
    condition: Condition,
    targets: (usize, usize),
    builder: &mut Builder<'_>,
    steps: &mut Vec<BodyStep>,
) -> Option<JoinPoint> {
    let (then_pc, else_pc) = targets;
    if then_pc <= branch_pc || else_pc <= branch_pc || then_pc > stop_pc || else_pc > stop_pc {
        return None;
    }

    let join = immediate_post_dominator(instructions, then_pc, else_pc, stop_pc, may_return)?;
    let (arm_stop, arm_may_return) = match join {
        JoinPoint::Merge(join_pc) => (join_pc, false),
        JoinPoint::Exit => (stop_pc, may_return),
    };

    let mut then_builder = Builder {
        ref_globals: builder.ref_globals,
        slots: builder.slots.clone(),
        inputs: builder.inputs.clone(),
        updates: Vec::new(),
        write_epoch: builder.write_epoch,
        total_nodes: builder.total_nodes,
    };
    let then_steps = analyze_region(
        instructions,
        then_pc,
        arm_stop,
        arm_may_return,
        &mut then_builder,
    )?;

    let mut else_builder = Builder {
        ref_globals: builder.ref_globals,
        slots: builder.slots.clone(),
        inputs: builder.inputs.clone(),
        updates: Vec::new(),
        write_epoch: builder.write_epoch,
        total_nodes: builder.total_nodes,
    };
    let else_steps = analyze_region(
        instructions,
        else_pc,
        arm_stop,
        arm_may_return,
        &mut else_builder,
    )?;

    merge_builders(
        builder,
        &condition,
        &then_builder,
        &else_builder,
        !then_steps.is_empty() || !else_steps.is_empty(),
    )?;

    if !then_steps.is_empty() || !else_steps.is_empty() {
        steps.push(BodyStep::If {
            condition,
            then_steps,
            else_steps,
        });
    }
    Some(join)
}

fn match_pattern_condition(
    object: usize,
    pattern: &Pat,
    builder: &mut Builder<'_>,
) -> Option<Condition> {
    match pattern {
        Pat::Lit(Lit::Int(n)) => {
            let n32 = *n;
            let left_expr = match builder.slots.get(object)?.as_ref()? {
                Value::Param(idx) => {
                    let idx = *idx;
                    match builder.inputs.get_mut(idx)? {
                        slot @ LoopInput::Ignored => *slot = LoopInput::Int,
                        LoopInput::Int => {}
                        LoopInput::Cell { .. } => return None,
                    }
                    Expr::Input(idx)
                }
                Value::Int(val)
                    if val.read_epoch.is_none() || val.read_epoch == Some(builder.write_epoch) =>
                {
                    let cloned = val.expr.clone();
                    builder.account_nodes(&cloned)?;
                    cloned
                }
                _ => return None,
            };
            Some(Condition {
                op: Comparison::Eq,
                left: left_expr,
                right: Expr::Constant(n32),
            })
        }
        Pat::Lit(Lit::Bool(expected)) => {
            let cond_opt = match builder.slots.get(object)?.as_ref()? {
                Value::Condition(bc)
                    if bc.read_epoch.is_none() || bc.read_epoch == Some(builder.write_epoch) =>
                {
                    Some(if *expected {
                        bc.cond.clone()
                    } else {
                        bc.cond.inverted()
                    })
                }
                Value::Bool(b) => Some(bool_to_condition(*b == *expected)),
                _ => None,
            }?;
            builder.account_nodes(&cond_opt.left)?;
            builder.account_nodes(&cond_opt.right)?;
            Some(cond_opt)
        }
        _ => None,
    }
}

fn compute_reachable(instructions: &[Instr], start: usize, stop_pc: usize) -> Option<Vec<bool>> {
    let mut reach = vec![false; stop_pc + 1];
    let mut stack = vec![start];
    while let Some(pc) = stack.pop() {
        if pc > stop_pc || reach[pc] {
            continue;
        }
        reach[pc] = true;
        if pc == stop_pc {
            continue;
        }
        match instructions.get(pc)? {
            Instr::Return { .. } | Instr::ReturnUnit => {}
            Instr::Jump { target } => {
                if *target <= pc || *target > stop_pc {
                    return None;
                }
                stack.push(*target);
            }
            Instr::MatchBranch {
                pattern, then_pc, ..
            } if matches!(pattern.as_ref(), Pat::Wild) => {
                if *then_pc <= pc || *then_pc > stop_pc {
                    return None;
                }
                stack.push(*then_pc);
            }
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            } => {
                if *then_pc <= pc || *else_pc <= pc || *then_pc > stop_pc || *else_pc > stop_pc {
                    return None;
                }
                stack.push(*then_pc);
                stack.push(*else_pc);
            }
            _ => stack.push(pc + 1),
        }
    }
    Some(reach)
}

fn immediate_post_dominator(
    instructions: &[Instr],
    then_pc: usize,
    else_pc: usize,
    stop_pc: usize,
    may_return: bool,
) -> Option<JoinPoint> {
    let reach_t = compute_reachable(instructions, then_pc, stop_pc)?;
    let reach_e = compute_reachable(instructions, else_pc, stop_pc)?;
    let first_common = (0..stop_pc).find(|&pc| reach_t[pc] && reach_e[pc]);
    if let Some(join) = first_common {
        return Some(JoinPoint::Merge(join));
    }
    if may_return {
        // Tail branches that each return directly inside the loop body have no
        // common forward PC before `else_pc`.
        if !reach_t[stop_pc] && !reach_e[stop_pc] {
            return Some(JoinPoint::Exit);
        }
        return None;
    }
    // Non-returning inner branches both exiting at `stop_pc`.
    (reach_t[stop_pc] && reach_e[stop_pc]).then_some(JoinPoint::Exit)
}

fn merge_builders(
    dst: &mut Builder<'_>,
    condition: &Condition,
    then_b: &Builder<'_>,
    else_b: &Builder<'_>,
    wrote_in_arms: bool,
) -> Option<()> {
    for i in 0..dst.inputs.len() {
        dst.inputs[i] = merge_input(then_b.inputs[i], else_b.inputs[i])?;
    }
    let next_epoch = then_b
        .write_epoch
        .max(else_b.write_epoch)
        .saturating_add(usize::from(wrote_in_arms));
    dst.write_epoch = next_epoch;
    dst.total_nodes = then_b.total_nodes.max(else_b.total_nodes);

    for slot_idx in 0..dst.slots.len() {
        let merged = match (
            then_b.slots[slot_idx].as_ref(),
            else_b.slots[slot_idx].as_ref(),
        ) {
            (None, None) => None,
            (Some(Value::Unit), Some(Value::Unit)) => Some(Value::Unit),
            (Some(Value::Param(a)), Some(Value::Param(b))) if a == b => Some(Value::Param(*a)),
            (Some(Value::Bool(a)), Some(Value::Bool(b))) if a == b => Some(Value::Bool(*a)),
            (Some(Value::Int(a)), Some(Value::Int(b))) => {
                if (wrote_in_arms && (a.read_epoch.is_some() || b.read_epoch.is_some()))
                    || a.read_epoch.is_some_and(|e| e != then_b.write_epoch)
                    || b.read_epoch.is_some_and(|e| e != else_b.write_epoch)
                {
                    return None;
                }
                let expr = Expr::Select {
                    condition: Box::new(condition.clone()),
                    then_val: Box::new(a.expr.clone()),
                    else_val: Box::new(b.expr.clone()),
                };
                dst.account_nodes(&expr)?;
                let read_epoch = if wrote_in_arms {
                    None
                } else {
                    a.read_epoch.or(b.read_epoch).map(|_| next_epoch)
                };
                Some(Value::Int(IntValue { expr, read_epoch }))
            }
            (Some(a), Some(b)) => {
                let ca = value_to_bool_cond(a, then_b.write_epoch, wrote_in_arms)?;
                let cb = value_to_bool_cond(b, else_b.write_epoch, wrote_in_arms)?;
                let expr = Expr::Select {
                    condition: Box::new(condition.clone()),
                    then_val: Box::new(cond_to_expr(&ca)),
                    else_val: Box::new(cond_to_expr(&cb)),
                };
                dst.account_nodes(&expr)?;
                Some(Value::Condition(BoolCondition {
                    cond: Condition {
                        op: Comparison::Ne,
                        left: expr,
                        right: Expr::Constant(0),
                    },
                    read_epoch: None,
                }))
            }
            _ => return None,
        };
        dst.slots[slot_idx] = merged;
    }
    Some(())
}

fn value_to_bool_cond(v: &Value, arm_epoch: usize, wrote_in_arms: bool) -> Option<Condition> {
    match v {
        Value::Bool(b) => Some(bool_to_condition(*b)),
        Value::Condition(bc)
            if !(wrote_in_arms && bc.read_epoch.is_some())
                && bc.read_epoch.is_none_or(|e| e == arm_epoch) =>
        {
            Some(bc.cond.clone())
        }
        _ => None,
    }
}

fn cond_to_expr(cond: &Condition) -> Expr {
    Expr::Select {
        condition: Box::new(cond.clone()),
        then_val: Box::new(Expr::Constant(1)),
        else_val: Box::new(Expr::Constant(0)),
    }
}

const fn merge_input(a: LoopInput, b: LoopInput) -> Option<LoopInput> {
    match (a, b) {
        (LoopInput::Ignored, other) | (other, LoopInput::Ignored) => Some(other),
        (LoopInput::Int, LoopInput::Int) => Some(LoopInput::Int),
        (
            LoopInput::Cell {
                kind: ka,
                written: wa,
            },
            LoopInput::Cell {
                kind: kb,
                written: wb,
            },
        ) if ka as u8 == kb as u8 => Some(LoopInput::Cell {
            kind: ka,
            written: wa || wb,
        }),
        _ => None,
    }
}
