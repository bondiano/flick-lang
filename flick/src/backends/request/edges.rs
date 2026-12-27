//! Which built-in modules the code of each built-in module names.

use std::borrow::Cow;
use std::collections::HashMap;

use flick_core::build::{LoweredBuiltin, builtin_edges_cached};
use flick_core::iface::{self, Interface};
use flick_core::ir;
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
