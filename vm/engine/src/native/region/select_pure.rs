//! What makes a function worth an entry, the globals it reads and its unboxed
//! 64-bit integers.

#![cfg(feature = "wasm-region-emit")]

use std::collections::BTreeSet;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FixedWidthIntrinsic, Intrinsic, ListIntrinsic};
use flick_core::numeric::{Arith, Num};

use crate::opcode::{
    BitOp, CompiledFunction, Immediate, Instr, Prepared as EnginePrepared, ValueSource,
};

/// The globals that `root` and what it calls can read, but for what closures read.
pub(super) fn globals_read(bytecode: &EnginePrepared, root: usize) -> Vec<usize> {
    let mut codes = BTreeSet::new();
    let mut globals = BTreeSet::new();
    let mut work = vec![root];
    while let Some(code) = work.pop() {
        if !codes.insert(code) {
            continue;
        }
        for instr in &bytecode.functions[code].instructions {
            instr.for_each_code_ref(|target| work.push(target));
            if let Instr::Global { global, .. } = instr
                && globals.insert(*global)
            {
                work.push(bytecode.globals[*global]);
            }
        }
    }
    globals.into_iter().collect()
}

pub(super) fn is_entry_worthy(instructions: &[Instr]) -> bool {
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
                | Instr::ListSortBy { .. }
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
                | Instr::RefMake { .. }
                | Instr::RefGet { .. }
                | Instr::RefSet { .. }
                | Instr::RefModify { .. }
                | Instr::RefSame { .. }
                | Instr::SeqOpen { .. }
                | Instr::SeqNext { .. }
                | Instr::Loop { .. }
                | Instr::GenerateStrict { .. }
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
