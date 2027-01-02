//! Queries computed on demand and kept with what they read.
//!
//! A [`Query`] is a kind of question about a program, answered by a provider:
//! a function of a key and of the queries it reads, and of nothing else. The
//! [`Graph`] keeps for each answer its [`Fingerprint`] and its reads, in the
//! order they happened. A later revision asks again only what it needs: it
//! brings the recorded reads up to date one after another and runs the
//! provider at the first whose fingerprint is another. A provider that then
//! gives the same fingerprint stops there, and nothing that read it runs.
//!
//! The order matters. A provider that reads a flag and then one of two files
//! must not be asked about the file of the old branch, which may be gone:
//! the reads up to the first that changed are the ones a new run would make
//! too, those after it may not be.
//!
//! What tells three things apart that a cache with one key mixes:
//! - the query, by its name and key, which an edit does not change;
//! - what the provider read, by the fingerprints in its trace;
//! - what it answered, by the fingerprint of the value.
//!
//! Inputs, such as the text of a file, are queries whose provider runs in
//! every revision that asks for them. An absent file is an answer as well,
//! with a fingerprint of its own.

mod engine;
mod graph;
#[cfg(feature = "native-project")]
mod saved;
mod settle;
#[cfg(test)]
mod tests;

use std::collections::hash_map::RandomState;
use std::fmt;
use std::hash::BuildHasher;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

pub(crate) use engine::{Engine, Providers, Reads};
pub use graph::Gave;
pub(crate) use graph::{Graph, Ran};
#[cfg(feature = "native-project")]
pub(crate) use graph::{Past, Stood};
#[cfg(feature = "native-project")]
pub(crate) use saved::Edges;

use crate::source::SourceFile;

/// A kind of question over a context `C`, what a run knows beside the graph.
/// A provider that takes from the context what no query it reads answers
/// for gives stale answers in later revisions.
pub(crate) trait Query<C: ?Sized>: 'static {
    type Value: Send + Sync + 'static;

    /// Names the query in saved graphs and in reports.
    const NAME: &'static str;
    /// Raised when the provider answers the same reads otherwise.
    const VERSION: u32;
    const KIND: Kind = Kind::Derived;
    /// Whether a saved graph holds the encoded value itself: of a small one
    /// that every run reads.
    const INLINE: bool = false;

    /// Whether a graph that stays in memory compares two answers instead of
    /// their fingerprints: of a value it costs less to compare than to hash.
    const COMPARED: bool = false;

    fn run(reads: &Reads<'_, C>, key: &str) -> Result<Self::Value, Stopped>;

    /// Whether two answers are alike, for a query that is [`Self::COMPARED`].
    fn same(_before: &Self::Value, _now: &Self::Value) -> bool {
        false
    }

    /// What tells two answers apart for those that read them. `None` takes the
    /// reads for it: of an answer that nothing but queries with fingerprints
    /// of their own look into, and that costs more to hash than to pass on.
    fn fingerprint(value: &Self::Value) -> Option<Fingerprint>;

    /// The value for a later process; `None` for one computed again there.
    fn encode(_value: &Self::Value) -> Option<Vec<u8>> {
        None
    }

    fn decode(_context: &C, _key: &str, _bytes: Vec<u8>) -> Option<Self::Value> {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// Reads the world outside, once in each revision that asks for it, and no
    /// query.
    Input,
    /// Reads other queries only.
    Derived,
}

/// 128 bits of a hash of the bytes that stand for a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Fingerprint(pub(crate) [u8; 16]);

impl Fingerprint {
    pub(crate) fn of(bytes: &[u8]) -> Self {
        Self::first_half(*blake3::hash(bytes).as_bytes())
    }

    /// Of the text of `source`, hashed once.
    pub(crate) fn of_source(source: &SourceFile) -> Self {
        Self(source.digest(|text| Self::of(text.as_bytes()).0))
    }

    /// Of several parts, told apart by their lengths.
    pub(crate) fn of_parts<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> Self {
        let mut hash = blake3::Hasher::new();
        for part in parts {
            hash.update(&(part.len() as u64).to_le_bytes());
            hash.update(part);
        }
        Self::first_half(*hash.finalize().as_bytes())
    }

    /// One that no answer had before and none will have.
    pub(crate) fn unlike_any() -> Self {
        static ASKED: AtomicU64 = AtomicU64::new(0);
        // each state hashes with keys of its own
        let part = || RandomState::new().hash_one(ASKED.fetch_add(1, Ordering::Relaxed));
        Self::of_parts([&part().to_le_bytes()[..], &part().to_le_bytes()])
    }

    fn first_half(hash: [u8; 32]) -> Self {
        let (half, _) = hash.split_first_chunk().expect("32 bytes");
        Self(*half)
    }
}

impl fmt::Display for Fingerprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for Fingerprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (self.0[..4].iter()).try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

/// Why a query has no answer. Nothing that met it is kept: a later request
/// starts from the answers of before.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Stopped {
    /// The caller no longer wants the answer.
    Cancelled,
    /// An answer is another now, or not known, and the caller wants only
    /// those that stand: see [`Reads::standing`].
    Unsettled,
    /// The queries that wait for each other, each with its key, from the one
    /// that closed the circle.
    Cycle(Vec<(String, String)>),
}

/// Where the encoded values of a saved graph live, by a hash of their bytes.
pub trait Values: Sync {
    /// The bytes that were saved as `id`, and no others: what reads them
    /// trusts them.
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>>;
    /// Keeps `bytes`; `None` when it cannot, and the value is computed again.
    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]>;
}
