//! Which functions can run over the heap, and which of them gain from it.

use std::collections::BTreeSet;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{Intrinsic, ListIntrinsic, ValueRep};
use flick_core::numeric::{Arith, Num};

use super::super::layout::TAG_MASK;
use super::super::select::RegionPlan;
use super::cells::split;
use super::dictionaries::getters;
use super::linear::is_linear;
use super::loops::leaving;
use super::make::{is_nominal, makes_object};
use super::patterns;
use crate::opcode::{Immediate, Instr, Prepared as EnginePrepared, ValueSource};

/// The regions of `bytecode` that read or make objects.
pub(super) struct HeapPlan {
    pub(super) regions: RegionPlan,
    /// The entries whose calls can make objects.
    pub(super) makers: BTreeSet<usize>,
    /// The entries that neither read nor make objects. They gain only when they
    /// pass on one, which the arena would copy.
    pub(super) movers: BTreeSet<usize>,
    /// The functions that can meet new objects: those a maker can run.
    pub(super) counting: BTreeSet<usize>,
    /// The functions that can leave a loop they do not run.
    pub(super) leaving: BTreeSet<usize>,
    /// The fields of dictionaries that can have a getter.
    pub(super) getters: BTreeSet<usize>,
}

pub(super) fn plan(bytecode: &EnginePrepared) -> HeapPlan {
    let mut plan = RegionPlan::analyze_heap(bytecode, |function| {
        (function.instructions.iter()).all(|instr| admits(bytecode, instr)) && is_linear(function)
    });
    let getters = getters(bytecode);
    let mut needed = BTreeSet::new();
    let mut makers = BTreeSet::new();
    let mut movers = BTreeSet::new();
    let mut counting = BTreeSet::new();
    for entry in &plan.entries {
        let reached = reachable(bytecode, &plan.pure_funcs, &getters, entry.code);
        let any = |test: &dyn Fn(&Instr) -> bool| {
            (reached.iter()).any(|&code| bytecode.functions[code].instructions.iter().any(test))
        };
        let allocates = any(&|instr| makes(bytecode, instr));
        if allocates {
            makers.insert(entry.code);
            counting.extend(reached.iter().copied());
        }
        if !allocates && !any(&reads_objects) {
            movers.insert(entry.code);
        }
        needed.extend(reached);
    }
    if movers.len() == plan.entries.len() {
        plan.entries.clear();
    }
    plan.pure_funcs = needed;
    let leaving = leaving(bytecode, &plan.pure_funcs);
    HeapPlan {
        regions: plan,
        leaving,
        makers,
        movers,
        counting,
        getters,
    }
}

fn makes(bytecode: &EnginePrepared, instr: &Instr) -> bool {
    if let Some(split) = split(instr, 0) {
        return makes(bytecode, &split.instr);
    }
    makes_object(bytecode, instr)
        || matches!(
            instr,
            Instr::VarMake { .. }
                | Instr::SeqOpen { .. }
                | Instr::SeqNext { .. }
                | Instr::Primitive {
                    kind: Intrinsic::List(ListIntrinsic::Get),
                    ..
                }
        )
}

/// Whether there is code over the heap for `instr`.
fn admits(bytecode: &EnginePrepared, instr: &Instr) -> bool {
    if let Some(split) = split(instr, 0) {
        return admits(bytecode, &split.instr);
    }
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
        | Instr::Method { .. }
        | Instr::LoadPool { .. }
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::VarMake { .. }
        | Instr::VarGet { .. }
        | Instr::VarSet { .. }
        | Instr::ReadCell { .. }
        | Instr::WriteCell { .. }
        | Instr::SeqOpen { .. }
        | Instr::SeqNext { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::DropReuse { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::SwitchTag(_)
        | Instr::ListGetBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::Primitive {
            kind:
                Intrinsic::StringLength
                | Intrinsic::NumberToFloat
                | Intrinsic::PrimitiveCompare
                | Intrinsic::List(ListIntrinsic::Length | ListIntrinsic::Get),
            ..
        } => true,
        Instr::Literal { value, .. } => is_immediate(*value),
        Instr::Neg { num, .. } => matches!(num, Num::Int | Num::Float),
        Instr::Binary { op, .. } if is_inline_op(*op) => true,
        Instr::Compute {
            op, left, right, ..
        }
        | Instr::CompareBranch {
            op, left, right, ..
        } if is_inline_op(*op) => is_plain(*left) && is_plain(*right),
        Instr::IntBit {
            op, left, right, ..
        } => !op.is_int64() && is_plain(*left) && right.is_none_or(is_plain),
        // the name of the constructor is a new string
        Instr::Field { field, .. } | Instr::FieldSlot { field, .. } => field != "_tag",
        Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. } => {
            patterns::is_covered(pattern)
        }
        Instr::Closure { captures, .. } if captures.is_empty() => true,
        Instr::ClosureSpec(op) if op.hit_pc != 0 || op.captures.is_empty() => true,
        Instr::Construct {
            tag,
            fields,
            dicts,
            rep: ValueRep::Cell,
            layout: None,
            ..
        }
        | Instr::Reuse {
            tag,
            fields,
            dicts,
            layout: None,
            ..
        } if is_nominal(&bytecode.tags[*tag], fields.len() + dicts.len()) => true,
        _ => makes_object(bytecode, instr),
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
        | Instr::Method { .. }
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::ListCb { .. } => true,
        Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. } => {
            patterns::reads_objects(pattern)
        }
        _ => false,
    }
}

/// The functions `code` can run, itself included. A closure can be any of them.
fn reachable(
    bytecode: &EnginePrepared,
    functions: &BTreeSet<usize>,
    getters: &BTreeSet<usize>,
    code: usize,
) -> BTreeSet<usize> {
    let mut reached = BTreeSet::from([code]);
    let mut work = vec![code];
    let mut any_closure = false;
    while let Some(code) = work.pop() {
        let mut found = Vec::new();
        for instr in &bytecode.functions[code].instructions {
            let applies = match instr {
                Instr::Apply { .. } | Instr::TailApply { .. } | Instr::ListCb { .. } => true,
                Instr::Method { field, .. } => getters.contains(field),
                _ => false,
            };
            match instr {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Loop { code, .. } => found.push(*code),
                Instr::Global { global, .. } => found.push(bytecode.globals[*global]),
                _ if applies && !any_closure => {
                    any_closure = true;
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
