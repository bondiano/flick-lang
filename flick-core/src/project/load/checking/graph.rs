//! The import graph of the loaded modules: their levels, each module after
//! those it imports.

use std::mem;

/// The modules by level of the import graph, each after every module it
/// imports; `None` when imports form a cycle.
pub(in crate::project::load) fn levels(edges: &[Vec<usize>]) -> Option<Vec<Vec<usize>>> {
    let mut waiting: Vec<usize> = edges.iter().map(Vec::len).collect();
    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); edges.len()];
    for (i, targets) in edges.iter().enumerate() {
        for &j in targets {
            importers[j].push(i);
        }
    }
    let mut level: Vec<usize> = (0..edges.len()).filter(|&i| waiting[i] == 0).collect();
    let mut levels = Vec::new();
    let mut placed = 0;
    while !level.is_empty() {
        placed += level.len();
        let mut next = Vec::new();
        for &i in &level {
            for &k in &importers[i] {
                waiting[k] -= 1;
                if waiting[k] == 0 {
                    next.push(k);
                }
            }
        }
        next.sort_unstable();
        levels.push(level);
        level = next;
    }
    (placed == edges.len()).then_some(levels)
}

/// The modules one at a time, each after those it imports as far as the
/// circles among them allow.
pub(super) fn one_by_one(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    fn visit(i: usize, edges: &[Vec<usize>], seen: &mut [bool], order: &mut Vec<Vec<usize>>) {
        if mem::replace(&mut seen[i], true) {
            return;
        }
        for &j in &edges[i] {
            visit(j, edges, seen, order);
        }
        order.push(vec![i]);
    }
    let mut seen = vec![false; edges.len()];
    let mut order = Vec::new();
    for i in 0..edges.len() {
        visit(i, edges, &mut seen, &mut order);
    }
    order
}
