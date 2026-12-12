//! Iterative Kosaraju SCC condensation and deterministic callee-before-caller ordering.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::mem;

/// Condenses a directed dependency graph (`edges[caller]` = callees) into strongly connected
/// components ordered strictly callees-before-callers.
///
/// Uses heap-allocated stacks in both Kosaraju passes so arbitrarily deep call chains never
/// overflow the native call stack. Members within each SCC are sorted in ascending vertex order,
/// and independent SCCs are ordered deterministically by their smallest member index via a
/// min-heap Kahn topological pass over the condensed DAG.
pub(super) fn condense_sccs(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let start_order: Vec<usize> = (0..edges.len()).collect();
    condense_sccs_with_start_order(edges, &start_order)
}

/// Runs iterative Kosaraju using an explicit vertex start order for pass 1, then normalizes each
/// SCC and emits the condensed DAG in canonical callee-before-caller order.
///
/// Exposed within `closed` so tests can permute start and adjacency orders directly and assert
/// invariance of the resulting SCCs and their topological order.
pub(super) fn condense_sccs_with_start_order(
    edges: &[Vec<usize>],
    start_order: &[usize],
) -> Vec<Vec<usize>> {
    let n = edges.len();
    if n == 0 {
        return Vec::new();
    }
    debug_assert_eq!(
        start_order.len(),
        n,
        "start_order must contain every vertex index once"
    );

    let mut reverse = vec![Vec::new(); n];
    for (from, targets) in edges.iter().enumerate() {
        for &target in targets {
            reverse[target].push(from);
        }
    }

    // Pass 1: iterative post-order DFS on the reverse graph (callee -> caller).
    let mut seen = vec![false; n];
    let mut finish_order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for &start in start_order {
        if mem::replace(&mut seen[start], true) {
            continue;
        }
        stack.push((start, 0));
        while let Some((v, next)) = stack.last_mut() {
            if let Some(&w) = reverse[*v].get(*next) {
                *next += 1;
                if !mem::replace(&mut seen[w], true) {
                    stack.push((w, 0));
                }
            } else {
                finish_order.push(*v);
                stack.pop();
            }
        }
    }

    // Pass 2: iterative DFS on the forward graph (caller -> callee) in reverse finish order.
    seen.fill(false);
    let mut raw_sccs = Vec::new();
    let mut forward_stack = Vec::new();
    for start in finish_order.into_iter().rev() {
        if mem::replace(&mut seen[start], true) {
            continue;
        }
        let mut group = Vec::new();
        forward_stack.push(start);
        while let Some(v) = forward_stack.pop() {
            group.push(v);
            for &w in &edges[v] {
                if !mem::replace(&mut seen[w], true) {
                    forward_stack.push(w);
                }
            }
        }
        group.sort_unstable();
        raw_sccs.push(group);
    }

    // Canonicalize SCC indices by each component's smallest vertex index, then emit callees first.
    raw_sccs.sort_unstable_by_key(|group| group[0]);
    order_condensed_dag(edges, raw_sccs)
}

fn order_condensed_dag(edges: &[Vec<usize>], mut sccs: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    let scc_count = sccs.len();
    let mut vertex_to_scc = vec![0_usize; edges.len()];
    for (scc_id, group) in sccs.iter().enumerate() {
        for &v in group {
            vertex_to_scc[v] = scc_id;
        }
    }

    let mut remaining_deps = vec![0_usize; scc_count];
    let mut callers_of: Vec<Vec<usize>> = vec![Vec::new(); scc_count];
    let mut dep_buf = Vec::new();
    for (scc_id, group) in sccs.iter().enumerate() {
        dep_buf.clear();
        for &v in group {
            for &target in &edges[v] {
                let target_scc = vertex_to_scc[target];
                if target_scc != scc_id {
                    dep_buf.push(target_scc);
                }
            }
        }
        dep_buf.sort_unstable();
        dep_buf.dedup();
        remaining_deps[scc_id] = dep_buf.len();
        for &callee_scc in &dep_buf {
            callers_of[callee_scc].push(scc_id);
        }
    }

    let mut ready = BinaryHeap::new();
    for (scc_id, &deps) in remaining_deps.iter().enumerate() {
        if deps == 0 {
            ready.push(Reverse(scc_id));
        }
    }

    let mut ordered = Vec::with_capacity(scc_count);
    while let Some(Reverse(scc_id)) = ready.pop() {
        ordered.push(mem::take(&mut sccs[scc_id]));
        for &caller_scc in &callers_of[scc_id] {
            remaining_deps[caller_scc] -= 1;
            if remaining_deps[caller_scc] == 0 {
                ready.push(Reverse(caller_scc));
            }
        }
    }
    debug_assert_eq!(
        ordered.len(),
        scc_count,
        "condensed SCC graph must be acyclic"
    );
    ordered
}
