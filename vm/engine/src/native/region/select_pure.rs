//! Pure instruction classification, entry-worthiness, and transitive dependency
//! helpers for native regions, split from `select.rs` to stay under 20 KB.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{
    FixedWidthIntrinsic, FloatIntrinsic, IntIntrinsic, Intrinsic, ListIntrinsic, Name,
};
use flick_core::numeric::{Arith, Num};

use crate::opcode::{
    BitOp, CompiledFunction, Immediate, Instr, Prepared as EnginePrepared, ValueSource,
};
use crate::opcode_meta::Purity;

pub(super) fn collect_transitive_deps(
    bytecode: &EnginePrepared,
    root_code: usize,
    pure_funcs: &BTreeSet<usize>,
    global_by_init: &BTreeMap<usize, Vec<usize>>,
) -> (BTreeSet<Name>, Vec<usize>) {
    let mut visited_codes = BTreeSet::new();
    let mut visited_globals = BTreeSet::new();
    let mut work = vec![root_code];
    let mut deps = BTreeSet::new();
    if let Some(gids) = global_by_init.get(&root_code) {
        for &gid in gids {
            if let Some(name) = bytecode.global_names.get(gid) {
                deps.insert(name.clone());
            }
        }
    }

    while let Some(code) = work.pop() {
        if !visited_codes.insert(code) || !pure_funcs.contains(&code) {
            continue;
        }
        for instr in &bytecode.functions[code].instructions {
            instr.for_each_code_ref(|target| {
                if pure_funcs.contains(&target) && !visited_codes.contains(&target) {
                    work.push(target);
                }
            });
            if let Instr::Global { global, .. } = instr
                && visited_globals.insert(*global)
            {
                if let Some(name) = bytecode.global_names.get(*global) {
                    deps.insert(name.clone());
                }
                if let Some(&init) = bytecode.globals.get(*global)
                    && !visited_codes.contains(&init)
                {
                    work.push(init);
                }
            }
        }
    }

    (deps, visited_globals.into_iter().collect())
}

pub(super) fn is_entry_worthy(instructions: &[Instr], _is_apply: bool) -> bool {
    if instructions.len() <= 4
        && instructions.iter().all(|instr| {
            matches!(
                instr,
                Instr::Drop { .. }
                    | Instr::Return { .. }
                    | Instr::Primitive {
                        kind: Intrinsic::List(
                            ListIntrinsic::Length
                                | ListIntrinsic::Get
                                | ListIntrinsic::Take
                                | ListIntrinsic::Drop
                        ),
                        ..
                    }
            )
        })
    {
        return false;
    }
    if instructions.len() > 3 {
        return true;
    }
    instructions.iter().any(|instr| {
        matches!(
            instr,
            Instr::Binary { .. }
                | Instr::Compute { .. }
                | Instr::Not { .. }
                | Instr::Neg { .. }
                | Instr::IntBit { .. }
                | Instr::Primitive { .. }
                | Instr::ListCb { .. }
                | Instr::StringPredicate { .. }
                | Instr::HostIntrinsic { .. }
                | Instr::Construct { .. }
                | Instr::Reuse { .. }
                | Instr::ReuseRecord { .. }
                | Instr::Project { .. }
                | Instr::ProjectOwned { .. }
                | Instr::Record { .. }
                | Instr::Field { .. }
                | Instr::FieldSlot { .. }
                | Instr::Update { .. }
                | Instr::Match { .. }
                | Instr::MatchFlag { .. }
                | Instr::MatchBranch { .. }
                | Instr::Apply { .. }
                | Instr::TailApply { .. }
                | Instr::Call { .. }
                | Instr::TailCall { .. }
                | Instr::Global { .. }
                | Instr::Dictionary { .. }
                | Instr::Method { .. }
                | Instr::LoadPool { .. }
                | Instr::VarMake { .. }
                | Instr::VarGet { .. }
                | Instr::VarSet { .. }
                | Instr::ReadCell { .. }
                | Instr::WriteCell { .. }
                | Instr::UpdateCell { .. }
                | Instr::RefSame { .. }
                | Instr::SeqOpen { .. }
                | Instr::SeqNext { .. }
                | Instr::Loop { .. }
                | Instr::Branch { .. }
                | Instr::CompareBranch { .. }
                | Instr::ListGetBranch { .. }
                | Instr::StringCharCodeAtBranch { .. }
                | Instr::SeqNextBranch { .. }
                | Instr::CompareOrdBranch { .. }
                | Instr::SwitchTag(_)
        ) || is_plugin_call(instr)
    })
}

#[cfg(feature = "vm-plugins")]
const fn is_plugin_call(instr: &Instr) -> bool {
    matches!(instr, Instr::Plugin { .. })
}

#[cfg(not(feature = "vm-plugins"))]
const fn is_plugin_call(_instr: &Instr) -> bool {
    false
}

fn first_branch_target(instrs: &[Instr]) -> usize {
    instrs
        .iter()
        .filter_map(|instr| match instr {
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            }
            | Instr::ListGetBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Instr::StringCharCodeAtBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Instr::SeqNextBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            } => Some((*then_pc).min(*else_pc)),
            Instr::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            } => Some((*lt_pc).min(*eq_pc).min(*gt_pc)),
            Instr::SwitchTag(op) => Some(
                op.arms
                    .iter()
                    .map(|arm| arm.target_pc)
                    .fold(op.default_pc, usize::min),
            ),
            _ => None,
        })
        .filter(|&pc| pc > 0)
        .min()
        .unwrap_or(instrs.len())
}

pub(super) fn entry_applies_impure_closure(
    bytecode: &EnginePrepared,
    code: usize,
    pure_funcs: &BTreeSet<usize>,
) -> bool {
    let instrs = &bytecode.functions[code].instructions;
    let first_target = first_branch_target(instrs);

    let mut impure_slots = BTreeSet::new();
    let mut pc = 0;
    while pc < first_target {
        let instr = &instrs[pc];
        if let Instr::GuardInlined { miss_pc, .. } = instr {
            pc = *miss_pc;
            continue;
        }
        match instr {
            Instr::Closure {
                dst, code: target, ..
            } => {
                if pure_funcs.contains(target) {
                    impure_slots.remove(dst);
                } else {
                    impure_slots.insert(*dst);
                }
            }
            Instr::ClosureSpec(op) => {
                if pure_funcs.contains(&op.base_code) {
                    impure_slots.remove(&op.dst);
                } else {
                    impure_slots.insert(op.dst);
                }
            }
            Instr::Global { dst, global } => {
                if global_returns_impure_closure(bytecode, *global, pure_funcs) {
                    impure_slots.insert(*dst);
                } else {
                    impure_slots.remove(dst);
                }
            }
            Instr::Dup { src, dst } | Instr::Move { src, dst } => {
                if impure_slots.contains(src) {
                    impure_slots.insert(*dst);
                } else {
                    impure_slots.remove(dst);
                }
            }
            Instr::Apply { dst, function, .. } | Instr::TailApply { dst, function, .. } => {
                if impure_slots.contains(function) {
                    return true;
                }
                impure_slots.remove(dst);
            }
            Instr::ListCb { dst, args, .. } => {
                if args.first().is_some_and(|cb| impure_slots.contains(cb)) {
                    return true;
                }
                impure_slots.remove(dst);
            }
            _ if instr.meta().control.ends_block() => break,
            _ => {}
        }
        pc += 1;
    }
    false
}

fn global_returns_impure_closure(
    bytecode: &EnginePrepared,
    global: usize,
    pure_funcs: &BTreeSet<usize>,
) -> bool {
    let Some(&init) = bytecode.globals.get(global) else {
        return false;
    };
    matches!(
        bytecode.functions[init].instructions.as_slice(),
        [
            Instr::Closure {
                dst,
                code: target,
                ..
            },
            Instr::Return { value }
        ] if dst == value && !pure_funcs.contains(target)
    )
}

pub(super) fn is_pure_instr_syntax(instr: &Instr) -> bool {
    if matches!(instr, Instr::ListCb { .. }) {
        return true;
    }
    // a region would build an ordinary object where the Engine keeps the C layout
    if let Instr::Construct { rep, .. } | Instr::Record { rep, .. } = instr
        && rep.c_struct().is_some()
    {
        return false;
    }
    match instr.meta().purity {
        Purity::Pure => true,
        Purity::Impure => false,
        Purity::ConditionalIntrinsic => match instr {
            Instr::HostIntrinsic {
                kind: Intrinsic::Show,
                ..
            } => true,
            Instr::Primitive { kind, .. } => is_supported_region_primitive(*kind),
            _ => false,
        },
    }
}

pub(crate) const fn is_supported_region_primitive(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::Show
            | Intrinsic::NumberToFloat
            | Intrinsic::FloatMin
            | Intrinsic::FloatMax
            | Intrinsic::StringLength
            | Intrinsic::StringStartsWith
            | Intrinsic::StringIncludes
            | Intrinsic::PrimitiveCompare
            | Intrinsic::ArrayToList
            | Intrinsic::ListRange
            | Intrinsic::IntUnsafeDiv
            | Intrinsic::IntUnsafeRem
            | Intrinsic::List(
                ListIntrinsic::Length
                    | ListIntrinsic::Get
                    | ListIntrinsic::Set
                    | ListIntrinsic::Repeat
                    | ListIntrinsic::Reverse
                    | ListIntrinsic::Concat
                    | ListIntrinsic::Take
                    | ListIntrinsic::Drop
                    | ListIntrinsic::Slice
                    | ListIntrinsic::Zip
                    | ListIntrinsic::Unzip
                    | ListIntrinsic::TakeRight
                    | ListIntrinsic::DropRight
            )
            | Intrinsic::Float(
                FloatIntrinsic::ToString
                    | FloatIntrinsic::IsNaN
                    | FloatIntrinsic::IsFinite
                    | FloatIntrinsic::IsInteger
                    | FloatIntrinsic::IsSafeInteger
                    | FloatIntrinsic::Abs
                    | FloatIntrinsic::Floor
                    | FloatIntrinsic::Ceil
                    | FloatIntrinsic::Trunc
                    | FloatIntrinsic::Sqrt
                    | FloatIntrinsic::Log
                    | FloatIntrinsic::Round
            )
            | Intrinsic::Int(
                IntIntrinsic::Abs
                    | IntIntrinsic::BitNot
                    | IntIntrinsic::BitAnd
                    | IntIntrinsic::BitOr
                    | IntIntrinsic::BitXor
                    | IntIntrinsic::ShiftLeft
                    | IntIntrinsic::ShiftRight
                    | IntIntrinsic::ShiftRightUnsigned
            )
            | Intrinsic::FixedWidth(
                FixedWidthIntrinsic::ToInt8
                    | FixedWidthIntrinsic::ToInt16
                    | FixedWidthIntrinsic::ToInt32
                    | FixedWidthIntrinsic::ToInt64
                    | FixedWidthIntrinsic::ToUInt8
                    | FixedWidthIntrinsic::ToUInt16
                    | FixedWidthIntrinsic::ToUInt32
                    | FixedWidthIntrinsic::ToUInt64
                    | FixedWidthIntrinsic::ToFloat32
                    | FixedWidthIntrinsic::ToFloat64
                    | FixedWidthIntrinsic::Int64BitAnd
                    | FixedWidthIntrinsic::Int64BitOr
                    | FixedWidthIntrinsic::Int64BitXor
                    | FixedWidthIntrinsic::Int64BitNot
                    | FixedWidthIntrinsic::Int64ShiftLeft
                    | FixedWidthIntrinsic::Int64ShiftRight
                    | FixedWidthIntrinsic::Int64ShiftRightUnsigned
            )
    )
}

const fn is_unboxed_i64_binop(op: BinOp) -> bool {
    matches!(op, BinOp::Arith(arith, Num::Int64) if !matches!(arith, Arith::Pow))
}

const fn is_unboxed_i64_cmp(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    )
}

pub(super) const fn is_unboxed_i64_producer_fw(fw: FixedWidthIntrinsic) -> bool {
    matches!(
        fw,
        FixedWidthIntrinsic::ToInt64
            | FixedWidthIntrinsic::Int64BitAnd
            | FixedWidthIntrinsic::Int64BitOr
            | FixedWidthIntrinsic::Int64BitXor
            | FixedWidthIntrinsic::Int64BitNot
            | FixedWidthIntrinsic::Int64ShiftLeft
            | FixedWidthIntrinsic::Int64ShiftRight
            | FixedWidthIntrinsic::Int64ShiftRightUnsigned
    )
}

const fn is_unboxed_i64_consumer_fw(fw: FixedWidthIntrinsic) -> bool {
    is_unboxed_i64_producer_fw(fw)
        || matches!(
            fw,
            FixedWidthIntrinsic::ToInt8
                | FixedWidthIntrinsic::ToInt16
                | FixedWidthIntrinsic::ToInt32
                | FixedWidthIntrinsic::ToUInt8
                | FixedWidthIntrinsic::ToUInt16
                | FixedWidthIntrinsic::ToUInt32
                | FixedWidthIntrinsic::ToUInt64
                | FixedWidthIntrinsic::ToFloat32
                | FixedWidthIntrinsic::ToFloat64
        )
}

#[expect(
    clippy::too_many_lines,
    reason = "sound slot-level unboxed Int64 qualification pass"
)]
pub(super) fn compute_unboxed_i64(func: &CompiledFunction) -> Vec<bool> {
    let n = func.slots;
    let mut cand = vec![true; n];
    for &p in &func.params {
        if p < n {
            cand[p] = false;
        }
    }
    let mut has_writer = vec![false; n];
    let mut direct_base = vec![false; n];
    let reject = |cand: &mut [bool], s: usize| {
        if s < cand.len() {
            cand[s] = false;
        }
    };

    for instr in &func.instructions {
        instr.for_each_write_slot(|dst| {
            if dst < n {
                has_writer[dst] = true;
            }
        });
        match instr {
            Instr::Literal {
                dst,
                value: Immediate::Int64(_),
            }
            | Instr::Neg {
                dst,
                num: Num::Int64,
                ..
            } => {
                if *dst < n {
                    direct_base[*dst] = true;
                }
            }
            Instr::Binary { dst, op, .. } | Instr::Compute { dst, op, .. }
                if is_unboxed_i64_binop(*op) =>
            {
                if *dst < n {
                    direct_base[*dst] = true;
                }
            }
            Instr::IntBit { dst, op, .. } if op.is_int64() => {
                if *dst < n {
                    direct_base[*dst] = true;
                }
            }
            Instr::Primitive {
                dst,
                kind: Intrinsic::FixedWidth(fw),
                ..
            } if is_unboxed_i64_producer_fw(*fw) => {
                if *dst < n {
                    direct_base[*dst] = true;
                }
            }
            Instr::Dup { .. } | Instr::Move { .. } => {}
            _ => instr.for_each_write_slot(|dst| reject(&mut cand, dst)),
        }

        match instr {
            Instr::Drop { .. }
            | Instr::Dup { .. }
            | Instr::Move { .. }
            | Instr::Neg {
                num: Num::Int64, ..
            } => {}
            Instr::Binary { op, .. } if is_unboxed_i64_binop(*op) || is_unboxed_i64_cmp(*op) => {}
            Instr::Compute {
                op, left, right, ..
            }
            | Instr::CompareBranch {
                op, left, right, ..
            } if matches!(instr, Instr::CompareBranch { .. } if is_unboxed_i64_cmp(*op))
                || (matches!(instr, Instr::Compute { .. })
                    && (is_unboxed_i64_binop(*op) || is_unboxed_i64_cmp(*op))) =>
            {
                if let ValueSource::Cell(c) = *left {
                    reject(&mut cand, c);
                }
                if let ValueSource::Cell(c) = *right {
                    reject(&mut cand, c);
                }
            }
            Instr::UpdateCell { var, op, right }
                if is_unboxed_i64_binop(*op) || is_unboxed_i64_cmp(*op) =>
            {
                reject(&mut cand, *var);
                if let ValueSource::Cell(c) = *right {
                    reject(&mut cand, c);
                }
            }
            Instr::IntBit {
                op, left, right, ..
            } if op.is_int64() => {
                if let ValueSource::Cell(c) = *left {
                    reject(&mut cand, c);
                }
                if let Some(ValueSource::Cell(c)) = *right {
                    reject(&mut cand, c);
                }
                if matches!(
                    op,
                    BitOp::Int64ShiftLeft | BitOp::Int64ShiftRight | BitOp::Int64ShiftRightUnsigned
                ) && let Some(ValueSource::Slot(r)) = *right
                {
                    reject(&mut cand, r);
                }
            }
            Instr::Primitive {
                kind: Intrinsic::FixedWidth(fw),
                args,
                ..
            } if is_unboxed_i64_consumer_fw(*fw) => {
                if matches!(
                    fw,
                    FixedWidthIntrinsic::Int64ShiftLeft
                        | FixedWidthIntrinsic::Int64ShiftRight
                        | FixedWidthIntrinsic::Int64ShiftRightUnsigned
                ) {
                    for &arg in args.iter().skip(1) {
                        reject(&mut cand, arg);
                    }
                }
            }
            _ => instr.for_each_read_slot(|s| reject(&mut cand, s)),
        }
    }

    for s in 0..n {
        if !has_writer[s] {
            cand[s] = false;
        }
    }
    loop {
        let mut changed = false;
        for instr in &func.instructions {
            if let Instr::Dup { src, dst } | Instr::Move { src, dst } = instr
                && *dst < n
                && cand[*dst]
                && (*src >= n || !cand[*src])
            {
                cand[*dst] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut reachable = direct_base;
    loop {
        let mut changed = false;
        for instr in &func.instructions {
            if let Instr::Dup { src, dst } | Instr::Move { src, dst } = instr
                && *src < n
                && *dst < n
                && reachable[*src]
                && !reachable[*dst]
            {
                reachable[*dst] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for s in 0..n {
        cand[s] &= reachable[s];
    }
    cand
}
