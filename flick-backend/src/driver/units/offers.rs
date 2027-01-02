//! What the modules of a program offer the emission of the others, and which
//! of it an emission read.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::sync::{Arc, Mutex, PoisonError};

use serde::{Deserialize, Serialize};

use super::answers::Answer;
use crate::sha256;
use crate::shared::Shared;
use crate::units::{ModuleOutline, Offer};

/// An answer of `summarize` as it is kept: in the bytes, its table and then
/// the summary and the offers.
pub(crate) struct Outline {
    bytes: Shared,
    summary: Range<usize>,
    summary_digest: String,
    offers: HashMap<String, Range<usize>>,
    /// Of all offers with their names.
    digest: String,
}

#[derive(Serialize, Deserialize)]
struct Table {
    summary: usize,
    summary_digest: String,
    /// The names in the order of the offers, with the length of each.
    offers: Vec<(String, usize)>,
    digest: String,
}

impl Outline {
    pub fn new(outline: &ModuleOutline) -> Self {
        let offers = &outline.offers;
        let names: Vec<_> = (offers.iter())
            .map(|Offer { name, value }| (name.clone(), value.len()))
            .collect();
        let mut signed = Vec::new();
        ciborium::into_writer(&names, &mut signed).expect("plain names encode");
        signed.extend(offers.iter().flat_map(|o| &o.value));
        let table = Table {
            summary: outline.summary.len(),
            summary_digest: sha256(&outline.summary),
            offers: names,
            digest: sha256(&signed),
        };
        let mut bytes = Vec::new();
        ciborium::into_writer(&table, &mut bytes).expect("a plain table encodes");
        bytes.extend(&outline.summary);
        bytes.extend(offers.iter().flat_map(|o| &o.value));
        Self::decode(bytes.into()).expect("an outline that was just made")
    }

    pub fn summary(&self) -> &[u8] {
        &self.bytes[self.summary.clone()]
    }

    pub fn summary_digest(&self) -> &str {
        &self.summary_digest
    }

    fn offer(&self, name: &str) -> Option<&[u8]> {
        Some(&self.bytes[self.offers.get(name)?.clone()])
    }
}

impl Answer for Outline {
    fn encode(&self) -> Vec<u8> {
        self.bytes.to_vec()
    }

    fn decode(bytes: Shared) -> Option<Self> {
        let mut rest = &bytes[..];
        let table: Table = ciborium::from_reader(&mut rest).ok()?;
        let mut at = bytes.len() - rest.len();
        let mut take = |length: usize| {
            let part = at..at.checked_add(length)?;
            at = part.end;
            (at <= bytes.len()).then_some(part)
        };
        let summary = take(table.summary)?;
        let offers = (table.offers.into_iter())
            .map(|(name, length)| Some((name, take(length)?)))
            .collect::<Option<_>>()?;
        (at == bytes.len()).then_some(Self {
            summary,
            summary_digest: table.summary_digest,
            offers,
            digest: table.digest,
            bytes,
        })
    }
}

/// The offers of a build by module, a part for each plan that was carried out.
#[derive(Clone, Default)]
pub(crate) struct Offers(Vec<Arc<HashMap<String, Outline>>>);

impl Offers {
    pub fn add(&mut self, outlines: impl IntoIterator<Item = (String, Outline)>) {
        let outlines: HashMap<_, _> = outlines.into_iter().collect();
        if !outlines.is_empty() {
            self.0.push(Arc::new(outlines));
        }
    }

    fn get(&self, module: &str, name: &str) -> Option<&[u8]> {
        (self.0.iter().rev()).find_map(|part| part.get(module)?.offer(name))
    }

    fn digest(&self, module: &str, name: &str) -> Option<String> {
        self.get(module, name).map(sha256)
    }

    /// The digests of all the module offered.
    fn all(&self, module: &str) -> Vec<&str> {
        let parts = self.0.iter().filter_map(|part| part.get(module));
        parts.map(|outline| &*outline.digest).collect()
    }
}

/// The offers a call may read, which notes those it does.
#[derive(Clone)]
pub(crate) struct Reader {
    offers: Offers,
    read: Arc<Mutex<Names>>,
}

/// The names of offers by module.
type Names = BTreeMap<String, BTreeSet<String>>;

impl Reader {
    pub fn new(offers: &Offers) -> Self {
        Self {
            offers: offers.clone(),
            read: Arc::default(),
        }
    }

    /// The offer `name` of `module`; that there is none is noted as well.
    pub fn read(&self, module: &str, name: &str) -> Option<&[u8]> {
        let mut read = self.read.lock().unwrap_or_else(PoisonError::into_inner);
        if !(read.get(module)).is_some_and(|names| names.contains(name)) {
            (read.entry(module.to_owned()).or_default()).insert(name.to_owned());
        }
        self.offers.get(module, name)
    }

    /// What was read so far, as it was.
    pub fn reads(&self) -> Reads {
        let read = self.read.lock().unwrap_or_else(PoisonError::into_inner);
        let of_module = |(module, names): (&String, &BTreeSet<String>)| ModuleReads {
            module: module.clone(),
            all: (self.offers.all(module).into_iter())
                .map(str::to_owned)
                .collect(),
            offers: (names.iter())
                .map(|name| (name.clone(), self.offers.digest(module, name)))
                .collect(),
        };
        Reads(read.iter().map(of_module).collect())
    }
}

/// The offers an answer depends on.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Reads(Vec<ModuleReads>);

#[derive(Clone, Serialize, Deserialize)]
struct ModuleReads {
    module: String,
    /// The digests of all the module offered: with the same ones there is no
    /// need to look at each.
    all: Vec<String>,
    /// Each offer that was read, with its digest or that there was none.
    offers: Vec<(String, Option<String>)>,
}

impl Reads {
    /// Whether `offers` has all of it as it was.
    pub fn hold(&self, offers: &Offers) -> bool {
        self.0.iter().all(|of| {
            offers.all(&of.module) == of.all
                || (of.offers.iter())
                    .all(|(name, digest)| offers.digest(&of.module, name) == *digest)
        })
    }
}
