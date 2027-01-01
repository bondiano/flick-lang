//! What a graph keeps of each query between revisions.

use std::any::Any;
use std::collections::HashMap;
use std::mem;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

use super::{Engine, Fingerprint, Providers};

pub(super) type Value = Arc<dyn Any + Send + Sync>;

/// The answers of earlier revisions. [`Graph::begin`] takes it for one
/// revision at a time, so no query of an older one runs beside a newer.
#[derive(Default)]
pub(crate) struct Graph {
    pub(super) state: Mutex<State>,
    /// A node stopped running.
    pub(super) settled: Condvar,
    pub(super) revision: u64,
}

#[derive(Clone, Default)]
pub(super) struct State {
    /// The queries by number: the name, and the version of the provider the
    /// answers of the current nodes are from.
    pub(super) kinds: Vec<(Arc<str>, u32)>,
    pub(super) nodes: Vec<Node>,
    ids: HashMap<(u16, Arc<str>), u32>,
    /// What each running node reads now or read last, so also what a blocked
    /// one waits for. Every step is a read of this revision, so a circle of
    /// them is one of the program and not of the moment.
    pub(super) waiting: HashMap<u32, u32>,
    /// The providers that ran in this revision, in the order they finished.
    pub(super) ran: Vec<(u32, Option<u32>, bool)>,
}

/// One query: the number of its kind and its key, with the last answer.
#[derive(Clone)]
pub(super) struct Node {
    pub(super) kind: u16,
    pub(super) key: Arc<str>,
    pub(super) answer: Option<Answer>,
    /// The answers before it, the last first, for a text that comes back:
    /// an edit undone, or another branch. Only a graph that keeps values has
    /// them.
    pub(super) older: Vec<Answer>,
    /// The value in memory; an answer without one is loaded or run again
    /// when someone wants more than its fingerprint.
    pub(super) value: Option<Value>,
    pub(super) running: bool,
}

#[derive(Clone)]
pub(super) struct Answer {
    pub(super) fingerprint: Fingerprint,
    pub(super) reads: Arc<[Read]>,
    pub(super) kept: Option<Kept>,
    /// The last revision that found the answer current; 0 for none yet.
    pub(super) verified: u64,
    /// The revision that gave it this fingerprint.
    pub(super) changed: u64,
    /// The provider is of another version than the one that answered.
    pub(super) outdated: bool,
    /// How many times the graph was saved since a revision last wanted it.
    pub(super) idle: u8,
}

/// A read in a trace: the node and the fingerprint it had.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Read {
    pub(super) node: u32,
    pub(super) fingerprint: Fingerprint,
}

/// The encoded value of an answer.
#[derive(Clone)]
pub(super) enum Kept {
    Inline(Arc<[u8]>),
    Stored([u8; 32]),
}

/// A provider that ran, for reports.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Ran {
    pub(crate) query: String,
    pub(crate) key: String,
    /// The read that was not as before; `None` for a query without an answer
    /// before, with another provider or with a lost value, and for an input.
    pub(crate) because: Option<(String, String)>,
    /// It had an answer before.
    pub(crate) again: bool,
}

impl Graph {
    /// Starts a revision: what the inputs are now. The answers of before
    /// count again only once their reads are found the same.
    pub(crate) fn begin<C: ?Sized>(&mut self, providers: Providers<C>) -> Engine<'_, C> {
        self.revision += 1;
        let state = self.state.get_mut().unwrap_or_else(PoisonError::into_inner);
        state.ran.clear();
        state.waiting.clear();
        let kinds = providers.adopt(state);
        Engine::new(self, providers, kinds)
    }

    pub(super) fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The providers the last revision ran.
    pub(crate) fn ran(&self) -> Vec<Ran> {
        let state = self.lock();
        (state.ran.iter())
            .map(|&(id, because, again)| {
                let (query, key) = state.name(id);
                Ran {
                    query,
                    key,
                    because: because.map(|id| state.name(id)),
                    again,
                }
            })
            .collect()
    }

    /// Whether the last revision gave an answer that no saved graph has.
    #[cfg(feature = "native-project")]
    pub(crate) fn answered(&self) -> bool {
        !self.lock().ran.is_empty()
    }

    /// Whether it has an answer to a query that is `asked` for, by its name
    /// and key.
    #[cfg(feature = "native-project")]
    pub(crate) fn has(&self, asked: impl Fn(&str, &str) -> bool) -> bool {
        let state = self.lock();
        (state.nodes.iter())
            .filter(|node| node.answer.is_some())
            .any(|node| asked(&state.kinds[usize::from(node.kind)].0, &node.key))
    }

    /// Takes the answers of `other` too. They are of other projects, and like
    /// all of an earlier process count only once their reads are the same.
    /// They are a step nearer to being left out.
    #[cfg(feature = "native-project")]
    pub(crate) fn adopt(&mut self, other: Self) {
        let state = (self.state.get_mut()).unwrap_or_else(PoisonError::into_inner);
        let other = (other.state.into_inner()).unwrap_or_else(PoisonError::into_inner);
        let kinds: Vec<u16> = (other.kinds.iter())
            .map(|(name, version)| state.kind(name, *version))
            .collect();
        let places: Vec<u32> = (other.nodes.iter())
            .map(|node| state.node(kinds[usize::from(node.kind)], &node.key))
            .collect();
        for (node, &place) in other.nodes.into_iter().zip(&places) {
            let at = &mut state.nodes[place as usize];
            for answer in node.answer.into_iter().chain(node.older) {
                let reads = (answer.reads.iter())
                    .map(|read| Read {
                        node: places[read.node as usize],
                        ..*read
                    })
                    .collect();
                let idle = answer.idle.saturating_add(1);
                let answer = Answer {
                    reads,
                    idle,
                    ..answer
                };
                let mut known = at.answer.iter().chain(&at.older);
                if known.any(|known| known.reads == answer.reads) {
                    continue;
                }
                if at.answer.is_none() {
                    at.answer = Some(answer);
                } else {
                    at.older.push(answer);
                }
            }
            at.older.truncate(OLDER);
        }
    }

    /// Forgets the answers of queries that `keep` does not want.
    pub(crate) fn retain(&mut self, keep: impl Fn(&str, &str) -> bool) {
        let state = self.state.get_mut().unwrap_or_else(PoisonError::into_inner);
        for node in &mut state.nodes {
            if !keep(&state.kinds[usize::from(node.kind)].0, &node.key) {
                (node.answer, node.value) = (None, None);
                node.older.clear();
            }
        }
    }

    /// The keys of the query `name` that have an answer.
    #[cfg(test)]
    pub(crate) fn keys_of(&self, name: &str) -> Vec<String> {
        let state = self.lock();
        (state.nodes.iter())
            .filter(|node| node.answer.is_some() && *state.kinds[usize::from(node.kind)].0 == *name)
            .map(|node| node.key.to_string())
            .collect()
    }

    /// What the last answer of a query read, in order.
    #[cfg(test)]
    pub(crate) fn reads_of(&self, query: &str, key: &str) -> Option<Vec<(String, String)>> {
        let state = self.lock();
        let kind = state.kinds.iter().position(|(name, _)| **name == *query)?;
        let id = *state
            .ids
            .get(&(u16::try_from(kind).ok()?, Arc::from(key)))?;
        let answer = state.nodes[id as usize].answer.as_ref()?;
        Some(
            answer
                .reads
                .iter()
                .map(|read| state.name(read.node))
                .collect(),
        )
    }
}

/// How many answers before the last a node keeps.
const OLDER: usize = 3;

impl Node {
    /// Puts `answer` in the place of the last one, which stays among the
    /// older ones if `keep`.
    pub(super) fn replace(&mut self, answer: Answer, value: Option<Value>, keep: bool) {
        self.value = value;
        self.older.retain(|older| older.reads != answer.reads);
        let before = self.answer.replace(answer);
        let last = self.answer.as_ref().map(|answer| &answer.reads);
        if let Some(before) = before.filter(|before| keep && !before.outdated)
            && last != Some(&before.reads)
        {
            self.older.insert(0, before);
            self.older.truncate(OLDER);
        }
    }
}

impl State {
    /// The number of the query `name`, given one if it has none.
    pub(super) fn kind(&mut self, name: &str, version: u32) -> u16 {
        let found = self.kinds.iter().position(|(kind, _)| **kind == *name);
        let at = found.unwrap_or_else(|| {
            self.kinds.push((Arc::from(name), version));
            self.kinds.len() - 1
        });
        if mem::replace(&mut self.kinds[at].1, version) != version {
            for node in &mut self.nodes {
                if let Some(answer) = &mut node.answer
                    && usize::from(node.kind) == at
                {
                    answer.outdated = true;
                    node.older.clear();
                    node.value = None;
                }
            }
        }
        u16::try_from(at).expect("a handful of queries")
    }

    pub(super) fn node(&mut self, kind: u16, key: &str) -> u32 {
        let key: Arc<str> = Arc::from(key);
        *self
            .ids
            .entry((kind, key))
            .or_insert_with_key(|(kind, key)| {
                self.nodes.push(Node {
                    kind: *kind,
                    key: Arc::clone(key),
                    answer: None,
                    older: Vec::new(),
                    value: None,
                    running: false,
                });
                u32::try_from(self.nodes.len() - 1).expect("fewer than 2^32 queries")
            })
    }

    pub(super) fn name(&self, id: u32) -> (String, String) {
        let node = &self.nodes[id as usize];
        let kind = &self.kinds[usize::from(node.kind)].0;
        (kind.to_string(), node.key.to_string())
    }

    /// The nodes that wait for each other if `node` waits for `other`: from
    /// `other` along what each running node waits for, back to `node`.
    pub(super) fn circle(&self, node: u32, other: u32) -> Option<Vec<(String, String)>> {
        let mut path = vec![self.name(other)];
        let mut at = other;
        while at != node {
            at = *self.waiting.get(&at)?;
            path.push(self.name(at));
        }
        Some(path)
    }
}
