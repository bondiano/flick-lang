//! Trial deletion at Ref allocation safepoints. The arena contributes one
//! artificial owner per cell. All other owners are either edges inside the
//! trial graph or roots outside it (registers, suspended tasks, host pins...).
//! Only the arena owns the ability to detach a cell.

use std::collections::HashMap;

/// A small nursery for request-local cells. After a scan, amortize the next
/// one over growth of the surviving graph. Near a heap limit, scan earlier.
#[derive(Debug, Default)]
pub struct RefSchedule {
    next: usize,
    pressure: usize,
}

impl RefSchedule {
    #[must_use]
    pub fn due(&self, count: usize, bytes: usize, limit: Option<usize>) -> bool {
        count >= self.next.max(64)
            || (count != 0 && limit.is_some_and(|cap| bytes >= (cap / 2).max(self.pressure)))
    }

    pub fn scanned(&mut self, count: usize, bytes: usize, limit: Option<usize>) {
        self.next = count.saturating_add(count.max(64));
        self.pressure = limit.map_or(0, |cap| bytes.saturating_add(cap.saturating_sub(bytes) / 2));
    }
}

/// Keys are unique for the duration of a scan. Report each *physical* owned
/// edge once, including duplicates. A missing edge leaves external support,
/// so a value opaque to this visitor conservatively pins its descendants.
pub(crate) trait RefGraph {
    fn owners(&self, key: usize) -> usize;
    fn children(&self, key: usize, edges: &mut Vec<usize>);
}

/// Trial counts live only in scratch space. A zero in the table after the
/// second pass denotes a marked object (every discovered node has an owner).
pub(crate) fn unreachable(
    heap: &dyn RefGraph,
    roots: &[Option<usize>],
    pins: &[usize],
) -> Vec<bool> {
    let mut incoming = HashMap::<usize, usize>::new();
    let mut work = Vec::new();
    if pins.is_empty() && roots.iter().flatten().all(|&key| heap.owners(key) == 1) {
        return roots.iter().map(Option::is_some).collect();
    }
    work.extend(roots.iter().flatten().copied());
    while let Some(key) = work.pop() {
        let count = incoming.entry(key).or_default();
        *count += 1;
        if *count == 1 {
            heap.children(key, &mut work);
        }
    }

    // Only positive residual counts are expected. Fail closed on disagreement.
    for (&key, &count) in &incoming {
        if heap.owners(key) != count {
            work.push(key);
        }
    }
    work.extend_from_slice(pins);
    while let Some(key) = work.pop() {
        if let Some(count) = incoming.get_mut(&key)
            && *count != 0
        {
            *count = 0;
            heap.children(key, &mut work);
        }
    }
    roots
        .iter()
        .map(|root| root.is_some_and(|key| incoming[&key] != 0))
        .collect()
}
