//! The import graph of the loaded modules: their levels, each module after
//! those it imports.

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
