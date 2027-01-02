//! A graph as bytes, for a later process.
//!
//! It holds what every run looks at: the queries, their fingerprints and
//! reads, and small values. A large value is a reference to where
//! [`super::Values`] keeps it, and its loss only runs the provider again.
//! The host stores the bytes as one object, so a process reads the graph of
//! one revision whole or none; bytes that do not decode are no graph.

use std::mem;
use std::sync::{Arc, Condvar, Mutex};

use super::Fingerprint;
use super::graph::{Answer, Graph, Kept, Read, State};

/// The layout below, first in the bytes: another is no graph.
const LAYOUT: &[u8] = b"flick query graph 2\0";

/// How many times in a row a graph is saved without anyone asking for a query
/// before it leaves: a removed file, or a part of the project no command
/// checks any more.
const MOST_IDLE: u8 = 15;

impl Graph {
    /// The answers another process can start from: none of another
    /// provider, or that read one left out.
    pub(crate) fn save(&self) -> Vec<u8> {
        self.save_of(|_, _| true)
    }

    /// The same of the queries that are `wanted`, by name and key, with all
    /// that they read.
    pub(crate) fn save_of(&self, wanted: impl Fn(&str, &str) -> bool) -> Vec<u8> {
        let state = self.lock();
        let idle = |answer: &Answer| {
            if self.revision == 0 {
                answer.idle
            } else if answer.verified == self.revision {
                0
            } else {
                answer.idle + 1
            }
        };
        let mut place = vec![None; state.nodes.len()];
        let mut kept = Vec::new();
        // a read is not always before its reader: a changed branch may read a
        // query first asked for later, so the places are found by a walk
        let mut left: Vec<bool> = (state.nodes.iter())
            .map(|node| (node.answer.as_ref()).is_none_or(|a| a.outdated || idle(a) > MOST_IDLE))
            .collect();
        loop {
            let before = left.iter().filter(|left| **left).count();
            for (at, node) in state.nodes.iter().enumerate() {
                let reads = node.answer.iter().flat_map(|a| a.reads.iter());
                left[at] |= reads.into_iter().any(|read| left[read.node as usize]);
            }
            if left.iter().filter(|left| **left).count() == before {
                break;
            }
        }
        let mut asked: Vec<usize> = (state.nodes.iter().enumerate())
            .filter(|(_, node)| wanted(&state.kinds[usize::from(node.kind)].0, &node.key))
            .map(|(at, _)| at)
            .collect();
        let mut reached = vec![false; state.nodes.len()];
        while let Some(at) = asked.pop() {
            if !mem::replace(&mut reached[at], true) {
                let node = &state.nodes[at];
                let reads = (node.answer.iter().chain(&node.older)).flat_map(|a| a.reads.iter());
                asked.extend(reads.map(|read| read.node as usize));
            }
        }
        for (at, node) in state.nodes.iter().enumerate() {
            if let Some(answer) = (node.answer.as_ref()).filter(|_| reached[at] && !left[at]) {
                place[at] = Some(u32::try_from(kept.len()).expect("fewer than 2^32 queries"));
                kept.push((node, answer));
            }
        }
        let mut out = Writer(LAYOUT.to_vec());
        out.count(state.kinds.len());
        for (name, version) in &state.kinds {
            out.bytes(name.as_bytes());
            out.number(*version);
        }
        out.count(kept.len());
        for (node, answer) in kept {
            out.number(u32::from(node.kind));
            out.bytes(node.key.as_bytes());
            out.0.push(idle(answer));
            out.answer(answer, &place);
            let whole = |older: &&Answer| {
                (older.reads.iter()).all(|read| place[read.node as usize].is_some())
            };
            out.count(node.older.iter().filter(whole).count());
            for older in node.older.iter().filter(whole) {
                out.answer(older, &place);
            }
        }
        out.0
    }

    /// The graph [`Graph::save`] gave `bytes` of.
    pub(crate) fn restore(bytes: &[u8]) -> Option<Self> {
        let mut from = Reader(bytes.strip_prefix(LAYOUT)?);
        let mut state = State::default();
        for _ in 0..from.number()? {
            let name = from.text()?;
            state.kinds.push((Arc::from(name), from.number()?));
        }
        let nodes = from.number()?;
        for id in 0..nodes {
            let kind = u16::try_from(from.number()?).ok()?;
            if usize::from(kind) >= state.kinds.len() || state.node(kind, from.text()?) != id {
                return None;
            }
            let [idle] = from.array()?;
            let answer = from.answer(nodes)?;
            let older = (0..from.number()?)
                .map(|_| from.answer(nodes))
                .collect::<Option<_>>()?;
            let node = &mut state.nodes[id as usize];
            node.answer = Some(Answer { idle, ..answer });
            node.older = older;
        }
        from.0.is_empty().then(|| Self {
            state: Mutex::new(state),
            settled: Condvar::new(),
            revision: 0,
            explains: false,
        })
    }
}

/// The answers of a graph and what they read, for a look from outside.
pub(crate) struct Edges {
    pub(crate) nodes: Vec<Answered>,
}

pub(crate) struct Answered {
    pub(crate) query: String,
    pub(crate) key: String,
    pub(crate) fingerprint: Fingerprint,
    /// The encoded value, of a query whose values the graph itself holds.
    pub(crate) inline: Option<Vec<u8>>,
    /// The places of its reads in [`Edges::nodes`], in order.
    pub(crate) reads: Vec<usize>,
}

impl Graph {
    /// The last answers of a graph that was saved, in which each node has one.
    pub(crate) fn edges(&self) -> Edges {
        let state = self.lock();
        let nodes = (0..).zip(&state.nodes).filter_map(|(id, node)| {
            let (query, key) = state.name(id);
            let answer = node.answer.as_ref()?;
            Some(Answered {
                query,
                key,
                fingerprint: answer.fingerprint,
                inline: match &answer.kept {
                    Some(Kept::Inline(bytes)) => Some(bytes.to_vec()),
                    _ => None,
                },
                reads: answer.reads.iter().map(|r| r.node as usize).collect(),
            })
        });
        Edges {
            nodes: nodes.collect(),
        }
    }
}

struct Writer(Vec<u8>);

impl Writer {
    fn number(&mut self, number: u32) {
        self.0.extend(number.to_le_bytes());
    }

    fn count(&mut self, count: usize) {
        self.number(u32::try_from(count).expect("fewer than 2^32 items"));
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.count(bytes.len());
        self.0.extend(bytes);
    }
}

/// The part of an answer that a later process reads, with its reads at
/// their places in the bytes.
impl Writer {
    fn answer(&mut self, answer: &Answer, place: &[Option<u32>]) {
        self.0.extend(answer.fingerprint.0);
        self.count(answer.reads.len());
        for read in answer.reads.iter() {
            self.number(place[read.node as usize].expect("a kept read"));
            self.0.extend(read.fingerprint.0);
        }
        match &answer.kept {
            None => self.0.push(0),
            Some(Kept::Inline(bytes)) => {
                self.0.push(1);
                self.bytes(bytes);
            }
            Some(Kept::Stored(id)) => {
                self.0.push(2);
                self.0.extend(id);
            }
        }
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (first, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*first)
    }

    fn number(&mut self) -> Option<u32> {
        self.array().map(u32::from_le_bytes)
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = usize::try_from(self.number()?).ok()?;
        let (first, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(first)
    }

    /// An answer whose reads name some of `nodes` nodes.
    fn answer(&mut self, nodes: u32) -> Option<Answer> {
        let fingerprint = Fingerprint(self.array()?);
        let reads = (0..self.number()?)
            .map(|_| {
                let node = self.number().filter(|node| *node < nodes)?;
                let fingerprint = Fingerprint(self.array()?);
                Some(Read { node, fingerprint })
            })
            .collect::<Option<_>>()?;
        let kept = match self.array()? {
            [0] => None,
            [1] => Some(Kept::Inline(self.bytes()?.into())),
            [2] => Some(Kept::Stored(self.array()?)),
            _ => return None,
        };
        Some(Answer {
            fingerprint,
            reads,
            kept,
            verified: 0,
            changed: 0,
            outdated: false,
            idle: 0,
        })
    }

    fn text(&mut self) -> Option<&'a str> {
        str::from_utf8(self.bytes()?).ok()
    }
}
