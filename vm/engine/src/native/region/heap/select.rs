//! Which functions can run over the heap, and which of them gain from it.

use std::collections::BTreeSet;

use flick_core::ir::memory::{Intrinsic, ListIntrinsic, ValueRep};
use flick_core::ir::{BinOp, Pat};
use flick_core::numeric::{Arith, Num};

use super::super::emit_ops_match::is_simple_flag_pattern;
use super::super::layout::TAG_MASK;
use super::super::select::RegionPlan;
use crate::opcode::{Immediate, Instr, Prepared as EnginePrepared, ValueSource};

/// The regions of `bytecode` that read heap objects and write no memory.
pub(super) fn plan(bytecode: &EnginePrepared) -> RegionPlan {
    let mut plan = RegionPlan::analyze_heap(bytecode, |instr| only_reads(bytecode, instr));
    let mut needed = BTreeSet::new();
    plan.entries.retain(|entry| {
        let reached = reachable(bytecode, &plan.pure_funcs, entry.code);
        let reads = reached.iter().any(|&code| {
            bytecode.functions[code]
                .instructions
                .iter()
                .any(reads_objects)
        });
        if reads {
            needed.extend(reached);
        }
        reads
    });
    plan.entry_by_code = (plan.entries.iter().enumerate())
        .map(|(idx, entry)| (entry.code, idx))
        .collect();
    plan.pure_funcs = needed;
    plan
}

/// Whether the code for `instr` neither allocates nor stores.
fn only_reads(bytecode: &EnginePrepared, instr: &Instr) -> bool {
    match instr {
        Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::UnpackOwned { .. }
        | Instr::Not { .. }
        | Instr::Branch { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::MatchFail
        | Instr::Call { .. }
        | Instr::TailCall { .. }
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::Global { .. }
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::SwitchTag(_)
        | Instr::ListGetBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::Primitive {
            kind: Intrinsic::List(ListIntrinsic::Length),
            ..
        } => true,
        Instr::Literal { value, .. } => is_immediate(*value),
        Instr::Neg { num, .. } => matches!(num, Num::Int | Num::Float),
        Instr::Binary { op, .. } => is_inline_op(*op),
        Instr::Compute {
            op, left, right, ..
        }
        | Instr::CompareBranch {
            op, left, right, ..
        } => is_inline_op(*op) && is_plain(*left) && is_plain(*right),
        Instr::IntBit {
            op, left, right, ..
        } => !op.is_int64() && is_plain(*left) && right.is_none_or(is_plain),
        // the name of the constructor is a new string
        Instr::Field { field, .. } | Instr::FieldSlot { field, .. } => field != "_tag",
        Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. } => {
            is_simple_flag_pattern(pattern)
        }
        Instr::Closure { captures, .. } => captures.is_empty(),
        Instr::Construct {
            tag,
            fields,
            dicts,
            rep: ValueRep::Cell,
            layout: None,
            ..
        } => fields.is_empty() && dicts.is_empty() && !bytecode.tags[*tag].starts_with('$'),
        _ => false,
    }
}

const fn is_immediate(value: Immediate) -> bool {
    match value {
        Immediate::Int64(_) | Immediate::UInt64(_) => false,
        Immediate::Float(float) => (float.to_bits() & TAG_MASK) != TAG_MASK,
        _ => true,
    }
}

const fn is_plain(source: ValueSource) -> bool {
    match source {
        ValueSource::Slot(_) => true,
        ValueSource::Immediate(value) => is_immediate(value),
        ValueSource::Cell(_) => false,
    }
}

const fn is_inline_op(op: BinOp) -> bool {
    match op {
        BinOp::Arith(arith, Num::Int) => !matches!(arith, Arith::Pow),
        BinOp::Arith(arith, Num::Float) => {
            matches!(arith, Arith::Add | Arith::Sub | Arith::Mul | Arith::Div)
        }
        BinOp::And
        | BinOp::Or
        | BinOp::Eq
        | BinOp::NotEq
        | BinOp::Same
        | BinOp::NotSame
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => true,
        _ => false,
    }
}

/// Whether `instr` reads an object, which the arena would need a copy of.
fn reads_objects(instr: &Instr) -> bool {
    match instr {
        Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::SwitchTag(_)
        | Instr::ListGetBranch { .. }
        | Instr::Primitive { .. }
        | Instr::Apply { .. }
        | Instr::TailApply { .. } => true,
        Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. } => {
            matches!(**pattern, Pat::Con(..) | Pat::List(..))
        }
        _ => false,
    }
}

/// The functions `code` can run, itself included. A closure can be any of them.
fn reachable(
    bytecode: &EnginePrepared,
    functions: &BTreeSet<usize>,
    code: usize,
) -> BTreeSet<usize> {
    let mut reached = BTreeSet::from([code]);
    let mut work = vec![code];
    let mut applied = false;
    while let Some(code) = work.pop() {
        let mut found = Vec::new();
        for instr in &bytecode.functions[code].instructions {
            match instr {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Loop { code, .. } => found.push(*code),
                Instr::Global { global, .. } => found.push(bytecode.globals[*global]),
                Instr::Apply { .. } | Instr::TailApply { .. } if !applied => {
                    applied = true;
                    let is_closure = |&code: &usize| bytecode.functions[code].params.len() == 2;
                    found.extend(functions.iter().copied().filter(is_closure));
                }
                _ => {}
            }
        }
        work.extend(found.into_iter().filter(|&code| reached.insert(code)));
    }
    reached
}
