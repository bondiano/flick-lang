//! Each answer is compared with one that is found in another way: a run comes
//! to the same states and edges again and again, so there is a wait when some
//! set of them is joined, is out of the ends and leaves nothing due.

use super::{Due, Lasso, Runs};

const STATES: usize = 4;

struct Case {
    edges: Vec<(usize, usize)>,
    due: Vec<Due>,
    starts: Vec<bool>,
    ends: Vec<bool>,
}

/// Numbers that are the same in each run.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, n: usize) -> usize {
        self.0 = (self.0.wrapping_mul(6_364_136_223_846_793_005)).wrapping_add(1_442_695_040_888);
        usize::try_from(self.0 >> 40).expect("24 bits") % n
    }

    fn flags(&mut self, n: usize, of: usize) -> Vec<bool> {
        (0..n).map(|_| self.below(of) == 0).collect()
    }

    fn case(&mut self) -> Case {
        let edges: Vec<_> = (0..self.below(7))
            .map(|_| (self.below(STATES), self.below(STATES)))
            .collect();
        let due = (0..self.below(3)).map(|_| {
            let taken = self.flags(edges.len(), 3);
            let mut able = self.flags(STATES, 3);
            for ((from, _), taken) in edges.iter().zip(&taken) {
                able[*from] |= taken;
            }
            let unknown = self.flags(STATES, 8);
            let able = able.into_iter().zip(unknown);
            Due {
                strong: self.below(2) == 0,
                taken,
                able: able.map(|(able, no)| (!no).then_some(able)).collect(),
            }
        });
        Case {
            due: due.collect(),
            starts: self.flags(STATES, 2),
            ends: self.flags(STATES, 3),
            edges,
        }
    }
}

/// The states that `edges` lead to from those of `states`, with them.
fn reached(mut states: u32, edges: &[(usize, usize)], keep: impl Fn(usize) -> bool) -> u32 {
    for _ in 0..STATES {
        for &(from, to) in edges {
            if states >> from & 1 == 1 && keep(to) {
                states |= 1 << to;
            }
        }
    }
    states
}

/// Whether a run can come to all of `states` and `edges` again and again, and
/// to nothing else, without putting off what is due.
fn is_fair(case: &Case, states: u32, edges: u32) -> bool {
    let has = |state: &usize| states >> state & 1 == 1;
    let chosen = |i: usize| edges >> i & 1 == 1;
    let own: Vec<_> = (0..case.edges.len()).filter(|&i| chosen(i)).collect();
    let pairs: Vec<_> = own.iter().map(|&i| case.edges[i]).collect();
    let joined = (0..STATES)
        .filter(has)
        .all(|s| reached(1 << s, &pairs, |_| true) == states)
        && pairs.iter().all(|(from, to)| has(from) && has(to));
    joined
        && case.due.iter().all(|due| {
            let mut never = (0..STATES).filter(has).map(|s| due.able[s] == Some(false));
            own.iter().any(|&i| due.taken[i])
                || if due.strong {
                    never.all(|never| never)
                } else {
                    never.any(|never| never)
                }
        })
}

fn exists(case: &Case, starts: Option<&[bool]>) -> bool {
    let out = |state: usize| !case.ends[state];
    let begin = match starts {
        None => 1,
        Some(starts) => (0..STATES)
            .filter(|&s| starts[s] && reached(1, &case.edges, |_| true) >> s & 1 == 1)
            .fold(0, |all, s| all | 1 << s),
    };
    let begin = (0..STATES)
        .filter(|&s| out(s))
        .fold(0, |all, s| all | (begin & 1 << s));
    let waiting = reached(begin, &case.edges, out);
    (1..1_u32 << STATES)
        .filter(|states| states & !waiting == 0)
        .any(|states| (0..1_u32 << case.edges.len()).any(|edges| is_fair(case, states, edges)))
}

/// What is wrong with a run as an answer.
fn flaw(case: &Case, starts: Option<&[bool]>, run: &Lasso) -> Option<&'static str> {
    let mut states = vec![0];
    for &edge in &run.way {
        let (from, to) = case.edges[edge];
        if states.last() != Some(&from) {
            return Some("an edge from another state");
        }
        states.push(to);
    }
    let around = &states[run.again..];
    if around.first() != around.last() {
        return Some("its end is not where it goes on from");
    }
    let since = states
        .iter()
        .rposition(|&s| case.ends[s])
        .map_or(0, |i| i + 1);
    let begins = match starts {
        None => since == 0,
        Some(starts) => states[since.min(states.len())..].iter().any(|&s| starts[s]),
    };
    if !begins || around.iter().any(|&s| case.ends[s]) {
        return Some("no wait");
    }
    let set = |all: &mut dyn Iterator<Item = usize>| all.fold(0_u32, |set, i| set | 1 << i);
    let states = set(&mut around.iter().copied());
    let edges = set(&mut run.way[run.again..].iter().copied());
    (!is_fair(case, states, edges)).then_some("something due is put off")
}

#[test]
fn a_wait_is_found_exactly_where_one_is() {
    let mut numbers = Numbers(7);
    let mut found = [0, 0];
    for i in 0..4_000 {
        let case = numbers.case();
        let starts = (i % 4 > 0).then_some(&case.starts[..]);
        let run = Runs::new(STATES, &case.edges, &case.due).without(starts, &case.ends);
        let wrong = run.as_ref().and_then(|run| flaw(&case, starts, run));
        assert_eq!(wrong, None, "{run:?} of {:?} {:?}", case.edges, case.due);
        let expected = exists(&case, starts);
        assert_eq!(run.is_some(), expected, "{:?} {:?}", case.edges, case.due);
        found[usize::from(expected)] += 1;
    }
    assert!(found.iter().all(|n| *n > 400), "{found:?}");
}

/// What is due keeps no run from going on: a run that has come to any state
/// has a way to go on from there that puts off nothing.
#[test]
fn what_is_due_never_rules_out_every_run() {
    let mut numbers = Numbers(11);
    for _ in 0..1_000 {
        let mut case = numbers.case();
        for due in &mut case.due {
            // able exactly where it can be taken
            for (state, able) in due.able.iter_mut().enumerate() {
                let mut own = case.edges.iter().zip(&due.taken);
                *able = Some(own.any(|((from, _), taken)| *taken && *from == state));
            }
        }
        let runs = Runs::new(STATES, &case.edges, &case.due);
        for state in 0..STATES {
            let from = reached(1 << state, &case.edges, |_| true);
            let all: Vec<_> = (0..STATES).filter(|s| from >> s & 1 == 1).collect();
            let fair = runs
                .parts(&all)
                .into_iter()
                .flat_map(|part| runs.fair(part));
            assert!(fair.count() > 0, "{:?} {:?}", case.edges, case.due);
        }
    }
}

/// Two circles that share the state 1: `0 <-> 1` and `1 <-> 2`. What is due
/// can happen in 2 alone, where it leads to 3.
#[test]
fn a_part_of_what_is_joined_can_be_fair_where_the_whole_is_not() {
    let edges = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3)];
    let run = |strong: bool, able: &[usize], starts: Option<&[bool]>| {
        let able = (0..STATES).map(|state| Some(able.contains(&state)));
        let due = [Due {
            strong,
            taken: vec![false, false, false, false, true],
            able: able.collect(),
        }];
        let ends = [false, false, false, true];
        Runs::new(STATES, &edges, &due).without(starts, &ends)
    };
    let lasso = |way: &[usize], again| {
        let way = way.to_vec();
        Some(Lasso { way, again })
    };
    // the circle without 2 is fair, and so is to stay at the start
    assert_eq!(run(true, &[2], None), lasso(&[], 0));
    // the wait starts in 2, which the run leaves
    let in_2 = [false, false, true, false];
    assert_eq!(run(true, &[2], Some(&in_2)), lasso(&[0, 2, 3], 3));
    // again and again is not all the time
    assert_eq!(run(false, &[0, 2], None), lasso(&[0], 1));
    assert_eq!(run(true, &[0, 1, 2], None), None);
    // each circle has a state where it cannot happen, and no state is one
    assert_eq!(run(false, &[0, 1, 2], None), None);
}
