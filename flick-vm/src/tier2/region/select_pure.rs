//! Pure instruction classification, entry-worthiness, and transitive dependency
//! helpers for Tier-2 regions, split from `select.rs` to stay under 20 KB.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{FloatIntrinsic, IntIntrinsic, Intrinsic, ListIntrinsic, Name};

use crate::tier1::opcode::{Instr, Prepared as Tier1Prepared};

pub(super) fn collect_transitive_deps(
    bytecode: &Tier1Prepared,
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
            match instr {
                Instr::ClosureSpec(op) => {
                    for target in [op.base_code, op.spec_code] {
                        if pure_funcs.contains(&target) && !visited_codes.contains(&target) {
                            work.push(target);
                        }
                    }
                }
                Instr::GuardInlined {
                    callee: Some((_, target)),
                    ..
                }
                | Instr::Call { code: target, .. }
                | Instr::TailCall { code: target, .. }
                | Instr::Loop { code: target, .. }
                | Instr::Closure { code: target, .. }
                    if pure_funcs.contains(target) && !visited_codes.contains(target) =>
                {
                    work.push(*target);
                }
                Instr::Global { global, .. } if visited_globals.insert(*global) => {
                    if let Some(name) = bytecode.global_names.get(*global) {
                        deps.insert(name.clone());
                    }
                    if let Some(&init) = bytecode.globals.get(*global)
                        && !visited_codes.contains(&init)
                    {
                        work.push(init);
                    }
                }
                _ => {}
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
                | Instr::Primitive { .. }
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

pub(super) fn entry_applies_impure_closure(
    bytecode: &Tier1Prepared,
    code: usize,
    pure_funcs: &BTreeSet<usize>,
) -> bool {
    let instrs = &bytecode.functions[code].instructions;
    let first_target = instrs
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
            } => Some((*then_pc).min(*else_pc)),
            _ => None,
        })
        .filter(|&pc| pc > 0)
        .min()
        .unwrap_or(instrs.len());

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
            Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::MatchBranch { .. }
            | Instr::Jump { .. }
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::LoopExit { .. }
            | Instr::MatchFail => break,
            _ => {}
        }
        pc += 1;
    }
    false
}

fn global_returns_impure_closure(
    bytecode: &Tier1Prepared,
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
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::Dup { .. }
        | Instr::Drop { .. }
        | Instr::Binary { .. }
        | Instr::Compute { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::Construct { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::BoxAggregate { .. }
        | Instr::UnboxBorrow { .. }
        | Instr::UnboxConsume { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Record { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Update { .. }
        | Instr::Match { .. }
        | Instr::MatchFlag { .. }
        | Instr::MatchBranch { .. }
        | Instr::Closure { .. }
        | Instr::ClosureSpec(_)
        | Instr::Move { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::UnpackOwned { .. }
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
        | Instr::Branch { .. }
        | Instr::CompareBranch { .. }
        | Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::Call { .. }
        | Instr::TailCall { .. }
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::Global { .. }
        | Instr::StringPredicate { .. }
        | Instr::MatchFail
        | Instr::HostIntrinsic {
            kind: Intrinsic::Show,
            ..
        } => true,
        Instr::Primitive { kind, .. } => is_supported_region_primitive(*kind),
        _ => false,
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
                    | ListIntrinsic::Take
                    | ListIntrinsic::Drop
                    | ListIntrinsic::Reverse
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
    )
}
