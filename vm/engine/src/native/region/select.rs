//! Purity analysis, transitive dependency discovery, and region entry selection.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::sync::Arc;

use flick_core::ir::memory::Name;

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::hot::{HotFunction, HotSet};
use super::select_pure::{
    collect_transitive_deps, entry_applies_impure_closure, is_entry_worthy, is_pure_instr_syntax,
};
use super::{RegionEntryKind, RegionEntryMeta};
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};

/// Analyzed pure region plan over a [`EnginePrepared`] bytecode image.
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
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) hot: Vec<(String, String, Arc<HotFunction>)>,
}

impl RegionPlan {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) fn analyze(bytecode: &EnginePrepared, hot: &HotSet) -> Self {
        let is_pure = |instr: &Instr| is_pure_instr_syntax(instr) || hot_call(instr, hot).is_some();
        Self::analyze_inner(bytecode, |func| func.instructions.iter().all(is_pure), hot)
    }

    /// Plans the functions `keeps` admits.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) fn analyze_heap(
        bytecode: &EnginePrepared,
        keeps: impl Fn(&CompiledFunction) -> bool,
    ) -> Self {
        Self::analyze_inner(bytecode, keeps, &[])
    }

    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    pub(crate) fn analyze_plain(bytecode: &EnginePrepared) -> Self {
        Self::analyze_inner(bytecode, |func| {
            func.instructions.iter().all(is_pure_instr_syntax)
        })
    }

    #[expect(
        clippy::too_many_lines,
        reason = "purity fixed-point, closure table, and dependency plan"
    )]
    fn analyze_inner(
        bytecode: &EnginePrepared,
        keeps: impl Fn(&CompiledFunction) -> bool,
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))] hot: &HotSet,
    ) -> Self {
        let mut pure_funcs: BTreeSet<usize> = bytecode
            .functions
            .iter()
            .enumerate()
            // native code is made while the program runs, which takes memory
            .filter(|(_, func)| func.reserve.is_none())
            .filter_map(|(idx, func)| keeps(func).then_some(idx))
            .collect();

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

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let used_hot = {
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
            used_hot
        };

        Self {
            pure_funcs,
            entries,
            entry_by_code,
            closure_targets,
            closure_table_index,
            referenced_globals: all_referenced_globals.into_iter().collect(),
            all_deps,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            hot: used_hot,
        }
    }
}

#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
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

#[cfg(all(
    not(feature = "vm-plugins"),
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
pub(crate) const fn hot_call<'a>(
    _instr: &Instr,
    _hot: &'a HotSet,
) -> Option<&'a (String, String, Arc<HotFunction>)> {
    None
}

fn compute_escaped_loop_exits(
    bytecode: &EnginePrepared,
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
