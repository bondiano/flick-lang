//! CFG block builder and escaping-closure analysis helpers for `facts.rs`.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};

use super::select::RegionPlan;
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};
use crate::opcode_meta::ControlFlow;

pub(super) fn collect_escaping_closures(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
) -> BTreeSet<usize> {
    let mut escaping = BTreeSet::new();
    for &code in &plan.functions {
        let func = &bytecode.functions[code];
        let mut closure_slots: BTreeMap<usize, usize> = BTreeMap::new();
        for instr in &func.instructions {
            if let Instr::Closure {
                dst, code: target, ..
            } = instr
            {
                closure_slots.insert(*dst, *target);
            } else if let Instr::ClosureSpec(op) = instr {
                closure_slots.insert(op.dst, op.base_code);
            } else if let Instr::Move { dst, src } | Instr::Dup { dst, src } = instr
                && let Some(&t) = closure_slots.get(src)
            {
                closure_slots.insert(*dst, t);
            }
            let mark_slot = |slot: usize, esc: &mut BTreeSet<usize>| {
                if let Some(&t) = closure_slots.get(&slot) {
                    esc.insert(t);
                }
            };
            match instr {
                Instr::Return { value }
                | Instr::Apply {
                    argument: value, ..
                }
                | Instr::TailApply {
                    argument: value, ..
                }
                | Instr::VarMake { src: value, .. }
                | Instr::VarSet { value, .. }
                | Instr::Yield { value, .. }
                | Instr::RefMake { src: value, .. }
                | Instr::RefSet { value, .. }
                | Instr::RefModify { func: value, .. }
                | Instr::ListSortBy { cmp: value, .. }
                | Instr::PerformScalar { arg: value, .. }
                | Instr::PerformUnitMemo { unit: value, .. }
                | Instr::WriteCell { value, .. }
                | Instr::Recovery {
                    selected: Some(value),
                    ..
                }
                | Instr::LoopExit {
                    value: Some(value), ..
                } => mark_slot(*value, &mut escaping),
                Instr::Construct { fields, dicts, .. } | Instr::Reuse { fields, dicts, .. } => {
                    for &s in fields.iter().chain(dicts.iter()) {
                        mark_slot(s, &mut escaping);
                    }
                }
                Instr::Record { fields, .. } | Instr::ReuseRecord { fields, .. } => {
                    for (_, s) in fields {
                        mark_slot(*s, &mut escaping);
                    }
                }
                Instr::Dictionary { entries, .. } => {
                    for &(_, s, _) in entries {
                        mark_slot(s, &mut escaping);
                    }
                }
                Instr::Try { body, selector, .. } => {
                    mark_slot(*body, &mut escaping);
                    mark_slot(*selector, &mut escaping);
                }
                Instr::Closure { captures, .. } => {
                    for &s in captures {
                        mark_slot(s, &mut escaping);
                    }
                }
                Instr::ClosureSpec(op) => {
                    for &s in &op.captures {
                        mark_slot(s, &mut escaping);
                    }
                }
                Instr::Call { args, .. }
                | Instr::TailCall { args, .. }
                | Instr::Loop { args, .. }
                | Instr::GenerateStrict { args, .. }
                | Instr::ListCb { args, .. }
                | Instr::Perform { args, .. }
                | Instr::Primitive { args, .. } => {
                    for &s in args {
                        mark_slot(s, &mut escaping);
                    }
                }
                _ => {}
            }
        }
    }
    escaping
}

/// The functions of the closures that `function` makes.
pub(super) fn closures_made(function: &CompiledFunction) -> BTreeSet<usize> {
    let mut made = BTreeSet::new();
    for instr in &function.instructions {
        if matches!(instr, Instr::Closure { .. } | Instr::ClosureSpec(_)) {
            instr.for_each_code_ref(|code| {
                made.insert(code);
            });
        }
    }
    made
}

/// The functions that get a specialized copy for some of their closures.
pub(super) fn specialized(bytecode: &EnginePrepared) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for instr in (bytecode.functions.iter()).flat_map(|function| &function.instructions) {
        if let Instr::ClosureSpec(op) = instr {
            found.insert(op.base_code);
        }
    }
    found
}

pub(super) fn build_cfg_blocks(
    instructions: &[Instr],
) -> (Vec<(usize, usize)>, BTreeMap<usize, usize>) {
    let len = instructions.len();
    let mut leaders = BTreeSet::new();
    if len > 0 {
        leaders.insert(0);
    }
    for (pc, instr) in instructions.iter().enumerate() {
        if instr.meta().control == ControlFlow::Branch
            || matches!(instr, Instr::GuardInlined { .. })
        {
            instr.for_each_pc_target(|target| {
                leaders.insert(target);
            });
            if pc + 1 < len {
                leaders.insert(pc + 1);
            }
        }
    }
    let list: Vec<usize> = leaders.into_iter().collect();
    let mut blocks = Vec::with_capacity(list.len().max(1));
    let mut bb_of_pc = BTreeMap::new();
    if list.is_empty() {
        blocks.push((0, 0));
        bb_of_pc.insert(0, 0);
        return (blocks, bb_of_pc);
    }
    for (idx, &start) in list.iter().enumerate() {
        let end = list.get(idx + 1).copied().unwrap_or(len);
        bb_of_pc.insert(start, idx);
        blocks.push((start, end));
    }
    (blocks, bb_of_pc)
}
