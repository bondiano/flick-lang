//! What a graph keeps of each query between revisions.

use std::any::Any;
use std::collections::HashMap;
use std::mem;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

use serde::Serialize;

#[cfg(feature = "native-project")]
use super::Values;
use super::{Engine, Fingerprint, Providers};

pub(super) type Value = Arc<dyn Any + Send + Sync>;

/// The answers of earlier revisions. [`Graph::begin`] takes it for one
/// revision at a time, so no query of an older one runs beside a newer.
#[derive(Default)]
pub(crate) struct Graph {
    pub(super) state: Mutex<State>,
    pub(super) revision: u64,
    /// Whether a revision keeps what it replaced, for [`Graph::replaced`].
    #[cfg(feature = "native-project")]
    pub(crate) explains: bool,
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
    /// What wakes the threads that wait for a running node. One signal for
    /// all nodes would wake every blocked thread at every node that settles.
    pub(super) settles: HashMap<u32, Arc<Condvar>>,
    /// How many times a thread that waited was woken.
    #[cfg(test)]
    pub(super) woken: usize,
    /// The new answers of this revision, in the order they came.
    pub(super) ran: Vec<Run>,
    /// How many answers this revision found standing, by kind.
    #[cfg(feature = "native-project")]
    pub(super) stood: Vec<Stood>,
    /// What this revision replaced, of a graph that explains.
    #[cfg(feature = "native-project")]
    pub(super) replaced: Vec<(u32, Past)>,
}

/// A new answer of `node`.
#[derive(Clone)]
pub(super) struct Run {
    pub(super) node: u32,
    /// The read that was not as before.
    pub(super) because: Option<u32>,
    pub(super) gave: Gave,
}

/// What a query without a standing answer gave.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Gave {
    /// The first answer: nothing was kept of it.
    First,
    /// The answer of before, so nothing that read it runs because of it.
    Same,
    /// Another answer than before.
    Changed,
    /// An answer before the last, whose reads came back. Its provider did
    /// not run.
    Returned,
}

impl Gave {
    /// What a provider gave whose answer of before was `before`.
    pub(super) fn after(before: Option<&Answer>, fingerprint: Fingerprint) -> Self {
        match before {
            None => Self::First,
            Some(answer) if answer.fingerprint == fingerprint => Self::Same,
            Some(_) => Self::Changed,
        }
    }
}

/// An answer that is or was in the graph, as far as it is still there.
#[cfg(feature = "native-project")]
#[derive(Clone)]
pub(crate) struct Past {
    pub(super) value: Option<Value>,
    pub(super) kept: Option<Kept>,
}

#[cfg(feature = "native-project")]
impl Past {
    pub(crate) fn value<T: Send + Sync + 'static>(&self) -> Option<Arc<T>> {
        self.value.clone()?.downcast().ok()
    }

    /// The encoded value, from `values` if they have it.
    pub(crate) fn bytes(&self, values: Option<&dyn Values>) -> Option<Vec<u8>> {
        match self.kept.as_ref()? {
            Kept::Inline(bytes) => Some(bytes.to_vec()),
            Kept::Stored(id) => values?.load(id),
        }
    }
}

/// How many answers of before counted again.
#[cfg(feature = "native-project")]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct Stood {
    /// Their reads were the same.
    pub(crate) confirmed: u64,
    /// Their values came from where an earlier process left them.
    pub(crate) loaded: u64,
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

/// A new answer, for reports.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Ran {
    pub(crate) query: String,
    pub(crate) key: String,
    /// The read that was not as before; `None` for a query without an answer
    /// before, with another provider or with a lost value, and for an input.
    pub(crate) because: Option<(String, String)>,
    pub(crate) gave: Gave,
}

impl Graph {
    /// Starts a revision: what the inputs are now. The answers of before
    /// count again only once their reads are found the same.
    pub(crate) fn begin<C: ?Sized>(&mut self, providers: Providers<C>) -> Engine<'_, C> {
        self.revision += 1;
        let state = self.state.get_mut().unwrap_or_else(PoisonError::into_inner);
        state.ran.clear();
        #[cfg(feature = "native-project")]
        {
            state.stood.clear();
            state.replaced.clear();
        }
        state.waiting.clear();
        state.settles.clear();
        let kinds = providers.adopt(state);
        Engine::new(self, providers, kinds)
    }

    pub(super) fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The new answers of the last revision.
    pub(crate) fn ran(&self) -> Vec<Ran> {
        let state = self.lock();
        (state.ran.iter())
            .map(|run| {
                let (query, key) = state.name(run.node);
                Ran {
                    query,
                    key,
                    because: run.because.map(|id| state.name(id)),
                    gave: run.gave,
                }
            })
            .collect()
    }

    /// Whether the last revision gave an answer that no saved graph has.
    #[cfg(feature = "native-project")]
    pub(crate) fn answered(&self) -> bool {
        self.lock().ran.iter().any(|run| run.gave != Gave::Same)
    }

    /// How many answers the last revision found standing, by query.
    #[cfg(feature = "native-project")]
    pub(crate) fn stood(&self) -> Vec<(String, Stood)> {
        let state = self.lock();
        (state.kinds.iter().zip(&state.stood))
            .map(|((name, _), stood)| (name.to_string(), *stood))
            .collect()
    }

    /// Each answer to `query` that the last revision replaced: its key, what
    /// it was and what it is.
    #[cfg(feature = "native-project")]
    pub(crate) fn replaced(&self, query: &str) -> Vec<(String, Past, Past)> {
        let state = self.lock();
        (state.replaced.iter())
            .filter_map(|(id, was)| {
                let node = &state.nodes[*id as usize];
                let now = Past {
                    value: node.value.clone(),
                    kept: node.answer.as_ref()?.kept.clone(),
                };
                let asked = *state.kinds[usize::from(node.kind)].0 == *query;
                asked.then(|| (node.key.to_string(), was.clone(), now))
            })
            .collect()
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
        let id = state.known(u16::try_from(kind).ok()?, key)?;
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
    /// Tells reports of a new answer of `node`.
    pub(super) fn ran(&mut self, node: u32, because: Option<u32>, gave: Gave) {
        self.ran.push(Run {
            node,
            because,
            gave,
        });
    }

    /// Counts an answer of `kind` that counted again.
    #[cfg(feature = "native-project")]
    pub(super) fn stands(&mut self, kind: u16, how: impl Fn(&mut Stood) -> &mut u64) {
        let kind = usize::from(kind);
        if self.stood.len() <= kind {
            self.stood.resize(self.kinds.len(), Stood::default());
        }
        *how(&mut self.stood[kind]) += 1;
    }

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

    /// The node of a query that someone asked for before.
    pub(super) fn known(&self, kind: u16, key: &str) -> Option<u32> {
        self.ids.get(&(kind, Arc::from(key))).copied()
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
