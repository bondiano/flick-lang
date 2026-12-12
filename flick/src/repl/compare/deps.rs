//! IR item-level dependency traversal for `:compare` phrase graphs.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_core::project::Compilation;
use flick_ir::{Dict, Expr, ExprKind, Item, ItemKind, Module, Pat};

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
        item.each_body(&mut |expr| collect_expr_refs(expr, &mut refs));
        all_refs.extend(refs.iter().cloned());
        for name in item_defined_names(item) {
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

fn item_defined_names(item: &Item) -> Vec<String> {
    match &item.kind {
        ItemKind::Value { name, .. } => vec![name.clone()],
        ItemKind::Destructure { pattern, .. } => {
            let mut names = Vec::new();
            collect_pat_names(pattern, &mut names);
            names
        }
        ItemKind::Instance { info, .. } => vec![info.name.clone()],
        ItemKind::Foreign(f) => vec![f.name.clone()],
        ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

fn collect_pat_names(pat: &Pat, out: &mut Vec<String>) {
    match pat {
        Pat::Bind(n) => out.push(n.clone()),
        Pat::Tuple(ps) | Pat::Con(_, ps) | Pat::Or(ps) => {
            for p in ps {
                collect_pat_names(p, out);
            }
        }
        Pat::List(ps, rest) => {
            for p in ps {
                collect_pat_names(p, out);
            }
            if let Some(r) = rest {
                collect_pat_names(r, out);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                collect_pat_names(p, out);
            }
        }
        Pat::Wild | Pat::Lit(_) => {}
    }
}

fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<(String, String)>) {
    match &expr.kind {
        ExprKind::Global { module, name, .. } if module.starts_with("Repl.P") => {
            out.insert((module.clone(), name.clone()));
        }
        ExprKind::Method { dict, .. } => collect_dict_refs(dict, out),
        ExprKind::Dicts(_, dicts) => {
            for d in dicts {
                collect_dict_refs(d, out);
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_refs(child, out));
}

fn collect_dict_refs(dict: &Dict, out: &mut BTreeSet<(String, String)>) {
    match dict {
        Dict::Instance { module, name, args } => {
            if module.starts_with("Repl.P") {
                out.insert((module.clone(), name.clone()));
                out.insert((module.clone(), "*".to_owned()));
            }
            for arg in args {
                collect_dict_refs(arg, out);
            }
        }
        Dict::Value { module, name } => {
            if module.starts_with("Repl.P") {
                out.insert((module.clone(), name.clone()));
            }
        }
        Dict::Structural { fields, .. } => {
            for f in fields {
                collect_dict_refs(f, out);
            }
        }
        Dict::Super { dict, .. } => collect_dict_refs(dict, out),
        Dict::Lambda { body, .. } => collect_dict_refs(body, out),
        Dict::Apply { func, args } => {
            collect_dict_refs(func, out);
            for arg in args {
                collect_dict_refs(arg, out);
            }
        }
        Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Given(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => {}
    }
}
