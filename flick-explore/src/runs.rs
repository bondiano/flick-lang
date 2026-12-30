//! Runs without an end over the states of a search: whether one of them stays
//! out of some states for ever without putting off what it may not put off.
//!
//! A run may stop in any state and stay in it, as a program does that nothing
//! wakes. So may a run that has more to do: only what is due forbids it.

use std::collections::{BTreeSet, VecDeque};

/// An action, or any of some, that no run puts off for ever.
#[derive(Debug, Clone)]
pub struct Due {
    /// Also when it cannot happen all the time, but again and again.
    pub strong: bool,
    /// Whether each edge is it.
    pub taken: Vec<bool>,
    /// Whether it can happen in each state. None where that is not known.
    pub able: Vec<Option<bool>>,
}

/// The states and what leads from one to another. The first state is the one
/// that every run starts in.
pub struct Runs<'g> {
    edges: &'g [(usize, usize)],
    due: &'g [Due],
    /// The edges that leave each state, and those that come to it.
    out: Vec<Vec<usize>>,
    into: Vec<Vec<usize>>,
}

/// A run: the edges of `way`, and then those from `again` on for ever. With
/// none there it stays in the last state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lasso {
    pub way: Vec<usize>,
    pub again: usize,
}

impl<'g> Runs<'g> {
    pub fn new(states: usize, edges: &'g [(usize, usize)], due: &'g [Due]) -> Self {
        let (mut out, mut into) = (vec![Vec::new(); states], vec![Vec::new(); states]);
        for (i, (from, to)) in edges.iter().enumerate() {
            out[*from].push(i);
            into[*to].push(i);
        }
        Runs {
            edges,
            due,
            out,
            into,
        }
    }

    /// A short run that comes to a state of `starts` and from there on to
    /// none of `ends`. Without `starts` it comes to none of `ends` at all.
    pub fn without(&self, starts: Option<&[bool]>, ends: &[bool]) -> Option<Lasso> {
        let begins = |state: usize| !ends[state] && starts.is_some_and(|starts| starts[state]);
        // each state before the wait at twice its number, and within it after that
        let mut seen = vec![false; 2 * ends.len()];
        let mut by = vec![None; 2 * ends.len()];
        let mut queue: Vec<usize> = match starts {
            Some(_) if begins(0) => vec![1, 0],
            Some(_) => vec![0],
            None if ends[0] => Vec::new(),
            None => vec![1],
        };
        for &node in &queue {
            seen[node] = true;
        }
        let mut next = 0;
        while let Some(&node) = queue.get(next) {
            next += 1;
            for &edge in &self.out[node / 2] {
                let to = self.edges[edge].1;
                let waits = node % 2 == 1;
                let goes = [!waits, if waits { !ends[to] } else { begins(to) }];
                for to in (goes.iter().zip(2 * to..)).filter_map(|(goes, to)| goes.then_some(to)) {
                    if !seen[to] {
                        seen[to] = true;
                        by[to] = Some((edge, node));
                        queue.push(to);
                    }
                }
            }
        }
        let way = |state: usize| {
            let (mut way, mut node) = (Vec::new(), 2 * state + 1);
            while let Some((edge, before)) = by[node] {
                way.push(edge);
                node = before;
            }
            way.reverse();
            way
        };
        let waiting = queue.iter().filter(|&node| node % 2 == 1);
        let waiting: Vec<usize> = waiting.map(|node| node / 2).collect();
        let parts = self.parts(&waiting).into_iter();
        let fair: Vec<BTreeSet<usize>> = parts.flat_map(|part| self.fair(part)).collect();
        let mut stays = vec![None; ends.len()];
        for (i, part) in fair.iter().enumerate() {
            for &state in part {
                stays[state] = Some(i);
            }
        }
        let (at, part) = (waiting.iter()).find_map(|&at| Some((at, stays[at]?)))?;
        let mut around = way(at);
        let again = around.len();
        around.extend(self.around(at, &fair[part]));
        // one that comes to rest later may still be the shorter one
        let rests = |state: &&usize| self.due.iter().all(|due| due.able[**state] == Some(false));
        let rest = waiting.iter().find(rests).map(|&state| way(state));
        Some(match rest {
            Some(way) if way.len() <= around.len() => Lasso {
                again: way.len(),
                way,
            },
            _ => Lasso { way: around, again },
        })
    }

    /// The parts of `states` that a run can go around in for ever: from each
    /// state of a part to each other one, within the part.
    fn parts(&self, states: &[usize]) -> Vec<Vec<usize>> {
        let mut left: BTreeSet<usize> = states.iter().copied().collect();
        let mut last = Vec::with_capacity(states.len());
        // each state after all that only it leads to
        for &state in states {
            let mut path = Vec::new();
            if left.remove(&state) {
                path.push((state, 0));
            }
            while let Some((state, next)) = path.last_mut() {
                if let Some(&edge) = self.out[*state].get(*next) {
                    *next += 1;
                    let to = self.edges[edge].1;
                    if left.remove(&to) {
                        path.push((to, 0));
                    }
                } else {
                    last.push(*state);
                    path.pop();
                }
            }
        }
        let mut left: BTreeSet<usize> = states.iter().copied().collect();
        let mut parts = Vec::new();
        for state in last.into_iter().rev() {
            if !left.remove(&state) {
                continue;
            }
            let mut part = vec![state];
            let mut next = 0;
            while let Some(&state) = part.get(next) {
                let from = self.into[state].iter().map(|&edge| self.edges[edge].0);
                part.extend(from.filter(|from| left.remove(from)));
                next += 1;
            }
            parts.push(part);
        }
        parts
    }

    /// The states of a part that a run can stay among without putting off
    /// what is due, again as parts.
    fn fair(&self, part: Vec<usize>) -> Vec<BTreeSet<usize>> {
        let mut open = vec![part];
        let mut fair = Vec::new();
        while let Some(part) = open.pop() {
            let within: BTreeSet<usize> = part.iter().copied().collect();
            let put_off = |due: &&Due| !self.taken(due, &within);
            let never = |state: &usize, due: &Due| due.able[*state] == Some(false);
            let mut due = self.due.iter().filter(put_off);
            // a smaller part has no more edges, and no other states
            if (due.clone()).any(|due| !due.strong && !part.iter().any(|s| never(s, due))) {
                continue;
            }
            match due.find(|due| due.strong && !part.iter().all(|s| never(s, due))) {
                None => fair.push(within),
                Some(due) => {
                    let rest: Vec<_> = part.into_iter().filter(|s| never(s, due)).collect();
                    open.extend(self.parts(&rest));
                }
            }
        }
        fair
    }

    fn taken(&self, due: &Due, within: &BTreeSet<usize>) -> bool {
        (within.iter().flat_map(|state| &self.out[*state]))
            .any(|&edge| due.taken[edge] && within.contains(&self.edges[edge].1))
    }

    /// The edges from `at` back to it that leave nothing due within a fair
    /// part. None when nothing is due as long as the run stays there.
    fn around(&self, at: usize, within: &BTreeSet<usize>) -> Vec<usize> {
        let never = |due: &Due, state: usize| due.able[state] == Some(false);
        let mut way: Vec<usize> = Vec::new();
        if self.due.iter().all(|due| never(due, at)) {
            return way;
        }
        let end = |way: &[usize]| way.last().map_or(at, |&edge| self.edges[edge].1);
        for due in self.due {
            let ends = |edge: usize| never(due, self.edges[edge].1);
            let more = if self.taken(due, within) {
                let done = way.iter().any(|&edge| due.taken[edge]);
                (!done).then(|| self.shortest(end(&way), within, |edge| due.taken[edge]))
            } else {
                let done = never(due, at) || way.iter().any(|&edge| ends(edge));
                (!done).then(|| self.shortest(end(&way), within, ends))
            };
            way.extend(more.into_iter().flatten());
        }
        if end(&way) != at {
            let back = |edge: usize| self.edges[edge].1 == at;
            way.extend(self.shortest(end(&way), within, back));
        }
        way
    }

    /// The shortest way from `here` that ends with an edge that `last` holds
    /// for.
    fn shortest(
        &self,
        here: usize,
        within: &BTreeSet<usize>,
        last: impl Fn(usize) -> bool,
    ) -> Vec<usize> {
        let mut from = vec![None; self.out.len()];
        let mut seen = BTreeSet::from([here]);
        let mut queue = VecDeque::from([here]);
        while let Some(state) = queue.pop_front() {
            for &edge in &self.out[state] {
                let to = self.edges[edge].1;
                if !within.contains(&to) {
                    continue;
                }
                if last(edge) {
                    let mut way = vec![edge];
                    let mut state = state;
                    while let Some(edge) = from[state] {
                        way.push(edge);
                        state = self.edges[edge].0;
                    }
                    way.reverse();
                    return way;
                }
                if seen.insert(to) {
                    from[to] = Some(edge);
                    queue.push_back(to);
                }
            }
        }
        Vec::new()
    }
}

#[cfg(test)]
mod tests;
