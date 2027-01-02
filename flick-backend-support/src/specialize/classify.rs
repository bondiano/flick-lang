//! Static type-driven fallback classification.
//!
//! Runs before any specialization instantiation begins. Uses Tarjan's SCC over
//! the top-level call graph to detect polymorphic recursion statically (without
//! waiting for a budget limit), alongside static detection of higher-rank
//! callbacks, packed modules / existentials, GADT constructors holding
//! dictionaries or existentials, and polymorphic `foreign` bindings. Imports
//! have no cycle, so a module tells all of that about its own definitions.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Expr, ExprKind, Foreign, TypeRef};

use super::index::{ItemEntry, Tables};
use super::type_util::{
    contains_exists_or_module, contains_open_record, has_free_type_vars, has_higher_rank_param,
    is_growing_type_arg,
};
use super::types::{DefKey, FallbackReason};

/// Static whole-program classification computed before specialization starts.
#[derive(Debug, Clone)]
pub(crate) struct Classification {
    /// Definitions statically forced to compile once over uniform boxed cells,
    /// with the primary reason.
    pub fallbacks: BTreeMap<DefKey, FallbackReason>,
}

impl Classification {
    /// Runs the static classification pass over the definitions of `tables`.
    pub(crate) fn of(tables: &Tables<'_>) -> Self {
        let mut fallbacks: BTreeMap<DefKey, FallbackReason> = BTreeMap::new();

        for (key, entry) in &tables.items {
            if let Some(reason) = reason_of_type(*entry) {
                fallbacks.insert(key.clone(), reason);
            }
        }

        detect_polymorphic_recursion(tables, &mut fallbacks);
        Classification { fallbacks }
    }

    pub(crate) fn fallback_reason(&self, key: &DefKey) -> Option<FallbackReason> {
        self.fallbacks.get(key).copied()
    }
}

/// Why the type of `entry` alone keeps it from being specialized.
pub(crate) fn reason_of_type(entry: ItemEntry<'_>) -> Option<FallbackReason> {
    match entry {
        ItemEntry::Foreign { foreign } => {
            is_polymorphic_foreign(foreign).then_some(FallbackReason::PolymorphicForeign)
        }
        ItemEntry::Value { ty: Some(t), .. } if has_higher_rank_param(t) => {
            Some(FallbackReason::HigherRankCallback)
        }
        ItemEntry::Value { ty: Some(t), .. } => {
            contains_exists_or_module(t).then_some(FallbackReason::PackedOrExistential)
        }
        _ => None,
    }
}

fn is_polymorphic_foreign(foreign: &Foreign) -> bool {
    if !foreign.type_params.is_empty() {
        return true;
    }
    foreign.ty.as_ref().is_some_and(|t| {
        has_free_type_vars(t)
            || has_higher_rank_param(t)
            || contains_exists_or_module(t)
            || contains_open_record(t)
    })
}

struct CallEdge {
    dst: usize,
    type_args: Vec<TypeRef>,
}

fn detect_polymorphic_recursion(
    tables: &Tables<'_>,
    fallbacks: &mut BTreeMap<DefKey, FallbackReason>,
) {
    let values: Vec<(DefKey, &[String], &Expr)> = tables
        .items
        .iter()
        .filter_map(|(key, entry)| match *entry {
            ItemEntry::Value {
                type_params, body, ..
            } => Some((key.clone(), type_params, body)),
            _ => None,
        })
        .collect();

    let id_of: BTreeMap<DefKey, usize> = values
        .iter()
        .enumerate()
        .map(|(i, (k, _, _))| (k.clone(), i))
        .collect();

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); values.len()];
    let mut call_edges: Vec<Vec<CallEdge>> = (0..values.len()).map(|_| Vec::new()).collect();

    for (src, (_, _, body)) in values.iter().enumerate() {
        let mut raw_calls = Vec::new();
        collect_global_calls(body, &mut raw_calls);
        let mut targets = BTreeSet::new();
        for (callee, type_args) in raw_calls {
            if let Some(&dst) = id_of.get(&callee) {
                targets.insert(dst);
                call_edges[src].push(CallEdge { dst, type_args });
            }
        }
        adj[src] = targets.into_iter().collect();
    }

    let sccs = tarjan_scc(values.len(), &adj);
    let mut scc_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (v, &scc) in sccs.iter().enumerate() {
        scc_members.entry(scc).or_default().push(v);
    }

    for members in scc_members.values() {
        let is_cyclic =
            members.len() > 1 || (members.len() == 1 && adj[members[0]].contains(&members[0]));
        if !is_cyclic || !members.iter().any(|&v| !values[v].1.is_empty()) {
            continue;
        }
        let scc_id = sccs[members[0]];
        let mut poly_rec = false;
        'outer: for &src in members {
            let src_params: BTreeSet<&str> = values[src].1.iter().map(String::as_str).collect();
            for edge in &call_edges[src] {
                if sccs[edge.dst] != scc_id {
                    continue;
                }
                let dst_params = values[edge.dst].1;
                if dst_params.is_empty() {
                    continue;
                }
                if edge.type_args.len() != dst_params.len()
                    || edge
                        .type_args
                        .iter()
                        .any(|arg| is_growing_type_arg(arg, &src_params))
                {
                    poly_rec = true;
                    break 'outer;
                }
            }
        }
        if poly_rec {
            for &v in members {
                if !values[v].1.is_empty() {
                    fallbacks
                        .entry(values[v].0.clone())
                        .or_insert(FallbackReason::PolymorphicRecursion);
                }
            }
        }
    }
}

fn collect_global_calls(root: &Expr, out: &mut Vec<(DefKey, Vec<TypeRef>)>) {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(expr) = stack.pop() {
        if let ExprKind::Global {
            module,
            name,
            type_args,
        } = &expr.kind
        {
            out.push(((module.clone(), name.clone()), type_args.clone()));
        }
        expr.each_child(&mut |child| children.push(child));
        while let Some(child) = children.pop() {
            stack.push(child);
        }
    }
}

/// Deterministic Tarjan strongly connected components algorithm over `0..n`.
fn tarjan_scc(n: usize, adj: &[Vec<usize>]) -> Vec<usize> {
    struct State<'a> {
        adj: &'a [Vec<usize>],
        next_index: usize,
        index: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        scc_id: Vec<usize>,
        next_scc: usize,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        let idx = st.next_index;
        st.next_index += 1;
        st.index[v] = Some(idx);
        st.lowlink[v] = idx;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.adj[v] {
            if st.index[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w]
                && let Some(w_idx) = st.index[w]
            {
                st.lowlink[v] = st.lowlink[v].min(w_idx);
            }
        }

        if Some(st.lowlink[v]) == st.index[v] {
            let id = st.next_scc;
            st.next_scc += 1;
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                st.scc_id[w] = id;
                if w == v {
                    break;
                }
            }
        }
    }

    let mut st = State {
        adj,
        next_index: 0,
        index: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        scc_id: vec![0; n],
        next_scc: 0,
    };
    for v in 0..n {
        if st.index[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.scc_id
}
