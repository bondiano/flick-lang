//! A graph as bytes, for a later process.
//!
//! It holds what every run looks at: the queries, their fingerprints and
//! reads, and small values. A large value is a reference to where
//! [`super::Values`] keeps it, and its loss only runs the provider again.
//! The host stores the bytes as one object, so a process reads the graph of
//! one revision whole or none; bytes that do not decode are no graph.

use std::sync::{Arc, Condvar, Mutex};

use super::Fingerprint;
use super::graph::{Answer, Graph, Kept, Read, State};

/// The layout below, first in the bytes: another is no graph.
const LAYOUT: &[u8] = b"flick query graph 1\0";

/// How many times in a row a graph is saved without anyone asking for a query
/// before it leaves: a removed file, or a part of the project no command
/// checks any more.
const MOST_IDLE: u8 = 15;

impl Graph {
    /// The answers another process can start from: none that is volatile, of
    /// another provider, or that read one left out.
    pub(crate) fn save(&self) -> Vec<u8> {
        let state = self.lock();
        let idle = |answer: &Answer| match answer.verified == self.revision {
            true => 0,
            false => answer.idle + 1,
        };
        let mut place = vec![None; state.nodes.len()];
        let mut kept = Vec::new();
        // a read is not always before its reader: a changed branch may read a
        // query first asked for later, so the places are found by a walk
        let mut left: Vec<bool> = (state.nodes.iter())
            .map(|node| {
                (node.answer.as_ref())
                    .is_none_or(|a| a.outdated || a.volatile || idle(a) > MOST_IDLE)
            })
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
        for (at, node) in state.nodes.iter().enumerate() {
            if let Some(answer) = node.answer.as_ref().filter(|_| !left[at]) {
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
            out.0.extend(answer.fingerprint.0);
            out.0.push(idle(answer));
            out.count(answer.reads.len());
            for read in answer.reads.iter() {
                out.number(place[read.node as usize].expect("a kept read"));
                out.0.extend(read.fingerprint.0);
            }
            match &answer.kept {
                None => out.0.push(0),
                Some(Kept::Inline(bytes)) => {
                    out.0.push(1);
                    out.bytes(bytes);
                }
                Some(Kept::Stored(id)) => {
                    out.0.push(2);
                    out.0.extend(id);
                }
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
            let fingerprint = Fingerprint(from.array()?);
            let [idle] = from.array()?;
            let reads = (0..from.number()?)
                .map(|_| {
                    let node = from.number().filter(|node| *node < nodes)?;
                    let fingerprint = Fingerprint(from.array()?);
                    Some(Read { node, fingerprint })
                })
                .collect::<Option<_>>()?;
            let kept = match from.array()? {
                [0] => None,
                [1] => Some(Kept::Inline(from.bytes()?.into())),
                [2] => Some(Kept::Stored(from.array()?)),
                _ => return None,
            };
            state.nodes[id as usize].answer = Some(Answer {
                fingerprint,
                reads,
                kept,
                verified: 0,
                changed: 0,
                outdated: false,
                volatile: false,
                idle,
            });
        }
        from.0.is_empty().then(|| Self {
            state: Mutex::new(state),
            settled: Condvar::new(),
            revision: 0,
        })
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

    fn text(&mut self) -> Option<&'a str> {
        str::from_utf8(self.bytes()?).ok()
    }
}
