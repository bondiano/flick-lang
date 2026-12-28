//! Iterative Kosaraju traversal shared by source inference and code identity.

use std::mem;

/// Strongly connected components in a graph indexed by declaration number.
/// Each component is sorted by declaration. Both passes use heap stacks.
pub(crate) fn components(edges: &[Vec<usize>], start_order: &[usize]) -> Vec<Vec<usize>> {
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

    raw_sccs
}
