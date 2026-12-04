//! Purity analysis, transitive dependency discovery, and region entry selection.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use flick_core::ir::memory::{FloatIntrinsic, IntIntrinsic, Intrinsic, ListIntrinsic, Name};

use super::hot::{HotFunction, HotSet};
use super::{RegionEntryKind, RegionEntryMeta};
use crate::tier1::opcode::{Instr, Prepared as Tier1Prepared};

/// Analyzed pure region plan over a [`Tier1Prepared`] bytecode image.
#[derive(Debug, Default)]
pub(crate) struct RegionPlan {
    pub(crate) pure_funcs: BTreeSet<usize>,
    pub(crate) entries: Vec<RegionEntryMeta>,
    pub(crate) entry_by_code: BTreeMap<usize, usize>,
    pub(crate) closure_targets: Vec<usize>,
    pub(crate) closure_table_index: BTreeMap<usize, usize>,
    pub(crate) referenced_globals: Vec<usize>,
    pub(crate) all_deps: BTreeSet<Name>,
    /// The hot intrinsics the pure functions call, as the region takes them in.
    pub(crate) hot: Vec<(String, String, Arc<HotFunction>)>,
}

impl RegionPlan {
    #[expect(
        clippy::too_many_lines,
        reason = "purity fixed-point, closure table, and dependency plan"
    )]
    pub(crate) fn analyze(bytecode: &Tier1Prepared, hot: &HotSet) -> Self {
        let mut pure_funcs: BTreeSet<usize> = bytecode
            .functions
            .iter()
            .enumerate()
            .filter_map(|(idx, func)| {
                func.instructions
                    .iter()
                    .all(|instr| is_pure_instr_syntax(instr) || hot_call(instr, hot).is_some())
                    .then_some(idx)
            })
            .collect();

        // Fixed-point pruning over direct calls, loops, global initializers,
        // and unconditional entry-block applications of known-impure closures.
        loop {
            let next: BTreeSet<usize> = pure_funcs
                .iter()
                .copied()
                .filter(|&code| {
                    bytecode.functions[code]
                        .instructions
                        .iter()
                        .all(|instr| match instr {
                            Instr::Call { code: target, .. }
                            | Instr::TailCall { code: target, .. }
                            | Instr::Loop { code: target, .. } => pure_funcs.contains(target),
                            Instr::Global { global, .. } => bytecode
                                .globals
                                .get(*global)
                                .is_some_and(|init| pure_funcs.contains(init)),
                            _ => true,
                        })
                        && !entry_applies_impure_closure(bytecode, code, &pure_funcs)
                })
                .collect();
            if next.len() == pure_funcs.len() {
                break;
            }
            pure_funcs = next;
        }

        if pure_funcs.is_empty() {
            return Self::default();
        }

        let mut global_by_init: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (gid, &init) in bytecode.globals.iter().enumerate() {
            global_by_init.entry(init).or_default().push(gid);
        }

        let mut all_referenced_globals = BTreeSet::new();
        let mut closure_targets = Vec::new();
        let mut closure_table_index = BTreeMap::new();
        for &code in &pure_funcs {
            let func = &bytecode.functions[code];
            if func.params.len() == 2 {
                let tidx = closure_targets.len();
                closure_targets.push(code);
                closure_table_index.insert(code, tidx);
            }
            for instr in &func.instructions {
                if let Instr::Global { global, .. } = instr {
                    all_referenced_globals.insert(*global);
                }
            }
        }

        let escaped_loops = compute_escaped_loop_exits(bytecode, &pure_funcs);

        let mut entries = Vec::new();
        let mut entry_by_code = BTreeMap::new();
        let mut all_deps = BTreeSet::new();
        for &code in &pure_funcs {
            let func = &bytecode.functions[code];
            let is_apply = !global_by_init.contains_key(&code) && func.params.len() == 2;
            if !is_entry_worthy(&func.instructions, is_apply) || !escaped_loops[&code].is_empty() {
                continue;
            }
            let (deps, referenced_globals) =
                collect_transitive_deps(bytecode, code, &pure_funcs, &global_by_init);
            all_deps.extend(deps.iter().cloned());
            all_referenced_globals.extend(referenced_globals.iter().copied());
            let kind = if func.params.is_empty() && global_by_init.contains_key(&code) {
                RegionEntryKind::Global
            } else if func.params.len() == 2 {
                RegionEntryKind::Apply
            } else {
                RegionEntryKind::Call
            };
            let integer_loop_candidates = direct_loop_targets(&func.instructions);
            let idx = entries.len();
            entry_by_code.insert(code, idx);
            entries.push(RegionEntryMeta {
                code,
                kind,
                param_count: func.params.len(),
                deps,
                referenced_globals,
                integer_loop_candidates,
            });
        }

        let mut used_hot: Vec<(String, String, Arc<HotFunction>)> = Vec::new();
        for &code in &pure_funcs {
            for instr in &bytecode.functions[code].instructions {
                if let Some(called) = hot_call(instr, hot)
                    && !used_hot
                        .iter()
                        .any(|(p, n, _)| (p, n) == (&called.0, &called.1))
                {
                    used_hot.push(called.clone());
                }
            }
        }

        Self {
            pure_funcs,
            entries,
            entry_by_code,
            closure_targets,
            closure_table_index,
            referenced_globals: all_referenced_globals.into_iter().collect(),
            all_deps,
            hot: used_hot,
        }
    }
}

/// The hot intrinsic an instruction calls with the arguments it takes.
#[cfg(feature = "vm-plugins")]
pub(crate) fn hot_call<'a>(
    instr: &Instr,
    hot: &'a HotSet,
) -> Option<&'a (String, String, Arc<HotFunction>)> {
    let Instr::Plugin {
        plugin,
        name,
        intrinsic: true,
        args,
        ..
    } = instr
    else {
        return None;
    };
    hot.iter()
        .find(|(p, n, f)| p == plugin && n == name && f.arity == args.len())
}

#[cfg(not(feature = "vm-plugins"))]
pub(crate) const fn hot_call<'a>(
    _instr: &Instr,
    _hot: &'a HotSet,
) -> Option<&'a (String, String, Arc<HotFunction>)> {
    None
}

fn compute_escaped_loop_exits(
    bytecode: &Tier1Prepared,
    pure_funcs: &BTreeSet<usize>,
) -> BTreeMap<usize, BTreeSet<usize>> {
    let mut escaped: BTreeMap<usize, BTreeSet<usize>> =
        pure_funcs.iter().map(|&c| (c, BTreeSet::new())).collect();
    let mut local_loops: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &code in pure_funcs {
        let mut loops = BTreeSet::new();
        let mut exits = BTreeSet::new();
        for instr in &bytecode.functions[code].instructions {
            match instr {
                Instr::Loop { id, .. } => {
                    loops.insert(*id);
                }
                Instr::LoopExit { id, .. } => {
                    exits.insert(*id);
                }
                _ => {}
            }
        }
        exits.retain(|id| !loops.contains(id));
        local_loops.insert(code, loops);
        escaped.insert(code, exits);
    }
    loop {
        let mut changed = false;
        for &code in pure_funcs {
            let mut next = escaped[&code].clone();
            let my_loops = &local_loops[&code];
            for instr in &bytecode.functions[code].instructions {
                if let Instr::Call { code: target, .. }
                | Instr::TailCall { code: target, .. }
                | Instr::Loop { code: target, .. } = instr
                    && let Some(t_exits) = escaped.get(target)
                {
                    for &id in t_exits {
                        if !my_loops.contains(&id) {
                            changed |= next.insert(id);
                        }
                    }
                }
            }
            escaped.insert(code, next);
        }
        if !changed {
            break;
        }
    }
    escaped
}

fn direct_loop_targets(instructions: &[Instr]) -> Vec<usize> {
    instructions
        .iter()
        .filter_map(|instr| match instr {
            Instr::Loop { code, .. } => Some(*code),
            _ => None,
        })
        .collect()
}

fn collect_transitive_deps(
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
                Instr::Call { code: target, .. }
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

fn is_entry_worthy(instructions: &[Instr], _is_apply: bool) -> bool {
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

/// A plugin call left in a pure function is a hot intrinsic's.
#[cfg(feature = "vm-plugins")]
const fn is_plugin_call(instr: &Instr) -> bool {
    matches!(instr, Instr::Plugin { .. })
}

#[cfg(not(feature = "vm-plugins"))]
const fn is_plugin_call(_instr: &Instr) -> bool {
    false
}

fn entry_applies_impure_closure(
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
    for instr in instrs.iter().take(first_target) {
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
            Instr::Global { dst, global } => {
                if global_returns_impure_closure(bytecode, *global, pure_funcs) {
                    impure_slots.insert(*dst);
                } else {
                    impure_slots.remove(dst);
                }
            }
            Instr::Dup { src, dst } => {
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
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::LoopExit { .. }
            | Instr::MatchFail => break,
            _ => {}
        }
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

fn is_pure_instr_syntax(instr: &Instr) -> bool {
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
        | Instr::Dictionary { .. }
        | Instr::Method { .. }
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
