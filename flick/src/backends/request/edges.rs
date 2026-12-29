//! Which built-in modules the code of each built-in module names.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::thread;

use flick_core::build::{LoweredBuiltin, builtin_edges_cached, builtin_module_at};
use flick_core::iface::{self, Interface};
use flick_core::ir;
use flick_core::project::Compilation;
use flick_core::world::PerWorld;

/// Precomputed dependency edges when an indexed stdlib bundle header is already
/// present; returns `None` on a cold cache so callers lower only reachable modules.
pub(super) fn cached_builtin_edges_of(stages_by_class: bool) -> Option<&'static [Vec<usize>]> {
    static CACHED: [PerWorld<Option<Vec<Vec<usize>>>>; 2] = [PerWorld::new(), PerWorld::new()];
    CACHED[usize::from(stages_by_class)]
        .get_or_init(|| builtin_edges_cached(stages_by_class))
        .as_deref()
}

pub(super) fn collect_builtin_edges(
    iface: Option<&Interface>,
    include_type_deps: bool,
    builtin_index: &HashMap<&str, usize>,
    out: &mut Vec<usize>,
) {
    if let Some(iface) = iface {
        for q in &iface.qualifiers {
            if let Some(&target) = builtin_index.get(q.as_str()) {
                out.push(target);
            }
        }
        for export in &iface.exports {
            if let Some(&target) = builtin_index.get(export.entity.module.as_str()) {
                out.push(target);
            }
            for via in &export.via {
                if let Some(&target) = builtin_index.get(via.as_str()) {
                    out.push(target);
                }
            }
        }
        if include_type_deps {
            for entity in iface::referenced_entities(iface) {
                if let Some(&target) = builtin_index.get(entity.module.as_str()) {
                    out.push(target);
                }
            }
        }
    }
}

/// Adds the built-in modules a selected one names: uses precomputed `edges`
/// from the indexed stdlib header unless `@native` selection changed the module
/// or no index header is available (cold cache).
pub(super) fn referenced_builtins(
    selected: Option<&(&'static LoweredBuiltin, Cow<'static, ir::Module>)>,
    builtin_names: &[&str],
    edges: Option<&[Vec<usize>]>,
    idx: usize,
    builtin_index: &HashMap<&str, usize>,
    out: &mut Vec<usize>,
) {
    if let Some((_, Cow::Owned(module))) = selected {
        module.each_referenced_module(&mut |name| out.extend(builtin_index.get(name)));
    } else if let Some(edge_row) = edges.and_then(|all| all.get(idx)) {
        let named = (edge_row.iter()).map(|&i| builtin_names[i]);
        out.extend(named.filter_map(|name| builtin_index.get(name)));
    } else if let Some((_, module)) = selected {
        module.each_referenced_module(&mut |name| out.extend(builtin_index.get(name)));
    }
}

/// Resolves reachable built-in module indices using precomputed `edges` without
/// decoding any CBOR, then decodes all reachable modules in parallel.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "parallel demand-driven stdlib IR selection using precomputed edges"
)]
pub(super) fn select_builtins_parallel<'a>(
    stages_by_class: bool,
    interfaces: &[Interface],
    compilation: &Compilation,
    reachability: &super::program::Reachability<'_>,
    builtin_names: &[&'a str],
    builtin_index: &HashMap<&'a str, usize>,
    edges: &[Vec<usize>],
    mut in_set: HashSet<&'a str>,
) -> Vec<Option<(&'static LoweredBuiltin, Cow<'static, ir::Module>)>> {
    let mut mask = vec![false; builtin_names.len()];
    let mut pending = Vec::new();
    let mark_idx = |name: &str,
                    mask: &mut [bool],
                    in_set: &mut HashSet<&'a str>,
                    pending: &mut Vec<usize>|
     -> bool {
        let Some(&idx) = builtin_index.get(name) else {
            return false;
        };
        if mask[idx] {
            return false;
        }
        mask[idx] = true;
        in_set.insert(builtin_names[idx]);
        pending.push(idx);
        true
    };
    for &root in &reachability.extra_roots {
        mark_idx(root, &mut mask, &mut in_set, &mut pending);
    }
    for item in &reachability.lang {
        if item.package.is_none() {
            mark_idx(&item.module, &mut mask, &mut in_set, &mut pending);
        }
    }
    for module in &compilation.modules {
        for imp in &module.imports {
            mark_idx(imp, &mut mask, &mut in_set, &mut pending);
        }
        for dep in module.interface.dependencies.keys() {
            mark_idx(dep, &mut mask, &mut in_set, &mut pending);
        }
        for q in &module.interface.qualifiers {
            mark_idx(q, &mut mask, &mut in_set, &mut pending);
        }
        module.ir.each_referenced_module(&mut |dep| {
            mark_idx(dep, &mut mask, &mut in_set, &mut pending);
        });
        if reachability.include_type_deps {
            for entity in iface::referenced_entities(&module.interface) {
                mark_idx(&entity.module, &mut mask, &mut in_set, &mut pending);
            }
        }
    }
    let mut scratch = Vec::new();
    loop {
        while let Some(idx) = pending.pop() {
            scratch.clear();
            referenced_builtins(
                None,
                builtin_names,
                Some(edges),
                idx,
                builtin_index,
                &mut scratch,
            );
            collect_builtin_edges(
                interfaces.get(idx),
                reachability.include_type_deps,
                builtin_index,
                &mut scratch,
            );
            for &target in &scratch {
                if !mask[target] {
                    mask[target] = true;
                    in_set.insert(builtin_names[target]);
                    pending.push(target);
                }
            }
        }
        let mut added = false;
        for &(svc, handler) in &reachability.root_handlers {
            if in_set.contains(svc) && mark_idx(handler, &mut mask, &mut in_set, &mut pending) {
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    let needed: Vec<usize> = mask
        .iter()
        .enumerate()
        .filter_map(|(i, &hit)| hit.then_some(i))
        .collect();
    let workers = needed.len().clamp(1, 8);
    if workers > 1 {
        thread::scope(|scope| {
            for w in 0..workers {
                let needed_ref = &needed;
                let _ = thread::Builder::new().spawn_scoped(scope, move || {
                    for &idx in needed_ref.iter().skip(w).step_by(workers) {
                        let _ = builtin_module_at(idx, stages_by_class);
                    }
                });
            }
        });
    }
    let mut selected = (0..builtin_names.len()).map(|_| None).collect::<Vec<_>>();
    for idx in needed {
        if let Some(lowered) = builtin_module_at(idx, stages_by_class) {
            selected[idx] = Some((lowered, lowered.module_for_cow(None)));
        }
    }
    selected
}
