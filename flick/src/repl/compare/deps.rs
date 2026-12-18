//! IR item-level dependency traversal for `:compare` phrase graphs.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_core::project::Compilation;
use flick_core::repl::{Via, each_reference, item_names};
use flick_ir::Module;

pub(super) type DepGraph = BTreeMap<(String, String), BTreeSet<(String, String)>>;

pub(super) fn build_item_dependency_graph(compilation: &Compilation) -> DepGraph {
    let mut graph: DepGraph = BTreeMap::new();
    for compiled in &compilation.modules {
        if !compiled.name.starts_with("Repl.P") {
            continue;
        }
        collect_module_edges(&compiled.ir, &mut graph);
    }
    graph
}

pub(super) fn reachable_items(
    graph: &DepGraph,
    roots: &[(String, String)],
) -> BTreeSet<(String, String)> {
    let mut visited: BTreeSet<(String, String)> = BTreeSet::new();
    let mut queue: VecDeque<(String, String)> = VecDeque::new();
    for root in roots {
        if visited.insert(root.clone()) {
            queue.push_back(root.clone());
        }
    }
    while let Some(node) = queue.pop_front() {
        if let Some(neighbors) = graph.get(&node) {
            for next in neighbors {
                if visited.insert(next.clone()) {
                    queue.push_back(next.clone());
                }
            }
        }
    }
    visited
}

pub(super) fn transitively_dependent_modules(
    graph: &DepGraph,
    omitted: &BTreeSet<String>,
) -> BTreeSet<String> {
    if omitted.is_empty() {
        return BTreeSet::new();
    }
    let mut reverse: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for ((src_mod, _), targets) in graph {
        for (dst_mod, _) in targets {
            if src_mod != dst_mod {
                reverse
                    .entry(dst_mod.clone())
                    .or_default()
                    .insert(src_mod.clone());
            }
        }
    }
    let mut tainted = omitted.clone();
    let mut queue: VecDeque<String> = omitted.iter().cloned().collect();
    while let Some(mod_name) = queue.pop_front() {
        if let Some(dependents) = reverse.get(&mod_name) {
            for dep in dependents {
                if tainted.insert(dep.clone()) {
                    queue.push_back(dep.clone());
                }
            }
        }
    }
    tainted
}

fn collect_module_edges(module: &Module, graph: &mut DepGraph) {
    let mut all_refs = BTreeSet::new();
    for item in &module.items {
        let mut refs = BTreeSet::new();
        each_reference(item, &mut |via, other, name| {
            if other.starts_with("Repl.P") {
                refs.insert((other.to_owned(), name.to_owned()));
                if via == Via::Instance {
                    refs.insert((other.to_owned(), "*".to_owned()));
                }
            }
        });
        all_refs.extend(refs.iter().cloned());
        for name in item_names(item) {
            graph
                .entry((module.name.clone(), name))
                .or_default()
                .extend(refs.iter().cloned());
        }
    }
    graph
        .entry((module.name.clone(), "*".to_owned()))
        .or_default()
        .extend(all_refs);
}
