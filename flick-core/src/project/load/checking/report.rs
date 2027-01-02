//! What a run did with the graph, for `--timings` and for tools: how much of
//! it stood, what ran again and why, and which interfaces changed.

use std::collections::{BTreeMap, HashMap};

use serde::Serialize;

use super::super::shared::Shared;
use super::facts::SEP;
use super::look::path_key;
use super::queries::{Exported, by_path, providers};
use super::{Checking, Loaded};
use crate::project::KeptInterface;
use crate::query::{Gave, Graph, Past, Query, Stood, Values};
use crate::types::named::Parts;

/// What one check of a project did. The lists are in the order of names, so
/// the same edit gives the same report.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct CheckReport {
    /// How often each query ran or was answered as before.
    pub queries: Vec<QueryCount>,
    /// The questions whose answer of before did not stand, inputs too.
    pub renewed: Vec<Renewed>,
    /// The modules whose importers see another interface.
    pub interfaces: Vec<InterfaceChange>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct QueryCount {
    pub query: String,
    /// It reads what no other query gives, as a text or a setting, and runs
    /// whenever it is asked.
    pub input: bool,
    pub ran: u64,
    /// Of those that ran, how many gave the answer of before.
    pub same: u64,
    /// Answers whose reads were found the same.
    pub confirmed: u64,
    /// Answers of an earlier text that came back without a run.
    pub returned: u64,
    /// Values read from the store.
    pub loaded: u64,
}

/// A question about the program: what it asks, of which module or setting,
/// and of the module that asks when the answer is for that one alone.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct Question {
    pub of: String,
    pub query: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub by: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Renewed {
    #[serde(flatten)]
    pub question: Question,
    /// The first of its reads that changed. An input has none, and neither
    /// has an answer whose value was lost.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub because: Option<Question>,
    pub gave: Gave,
}

/// The values of a module that its importers see otherwise.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct InterfaceChange {
    pub module: String,
    pub added: Vec<String>,
    pub changed: Vec<String>,
    pub removed: Vec<String>,
    /// Types, classes or instances changed, which every importer reads.
    pub types: bool,
}

/// The name of a module that is gone.
const GONE: &str = "a module that is gone";

impl Question {
    /// What `query` asks by `key`; `name` tells the module at a path.
    pub(super) fn of(query: &str, key: &str, name: &dyn Fn(&str) -> Option<String>) -> Self {
        let at = |path: &str| name(path).unwrap_or_else(|| GONE.to_owned());
        let (of, by) = match (query, key.split_once(SEP)) {
            ("named", Some((by, of))) | ("before", Some((of, by))) => (of.to_owned(), Some(at(by))),
            // a kind, a module and a name
            (_, Some((_, item))) => (item.replace(SEP, "."), None),
            (_, None) if by_path(query) => (at(key), None),
            (_, None) => (key.to_owned(), None),
        };
        Self {
            of,
            query: query.to_owned(),
            by,
        }
    }
}

impl CheckReport {
    /// What the last revision of `graph` did.
    pub(super) fn of(graph: &Graph, modules: &[Loaded], values: Option<&dyn Values>) -> Self {
        let names: HashMap<String, &str> = (modules.iter())
            .map(|module| (path_key(module), module.name.as_str()))
            .collect();
        let name = |path: &str| names.get(path).map(|&name| name.to_owned());
        let question = |(query, key): &(String, String)| Question::of(query, key, &name);
        let mut queries: BTreeMap<String, QueryCount> = BTreeMap::new();
        for (query, stood) in graph.stood() {
            let Stood { confirmed, loaded } = stood;
            let count = queries.entry(query).or_default();
            (count.confirmed, count.loaded) = (confirmed, loaded);
        }
        let mut renewed = Vec::new();
        for ran in graph.ran() {
            let count = queries.entry(ran.query.clone()).or_default();
            count.ran += u64::from(ran.gave != Gave::Returned);
            count.same += u64::from(ran.gave == Gave::Same);
            count.returned += u64::from(ran.gave == Gave::Returned);
            // every run asks for all inputs, and most say the same
            if ran.gave != Gave::First && (ran.gave != Gave::Same || ran.because.is_some()) {
                renewed.push(Renewed {
                    question: Question::of(&ran.query, &ran.key, &name),
                    because: ran.because.as_ref().map(question),
                    gave: ran.gave,
                });
            }
        }
        renewed.sort();
        let read = |past: &Past| match past.value::<Option<Shared>>() {
            Some(interface) => Parts::of((*interface).as_ref()?),
            None => Parts::of(KeptInterface::decode(past.bytes(values)?)?.shared()),
        };
        let mut interfaces: Vec<InterfaceChange> = (graph
            .replaced(<Exported as Query<Checking<'_>>>::NAME)
            .into_iter())
        .filter_map(|(module, before, now)| {
            InterfaceChange::between(module, &read(&before)?, &read(&now)?)
        })
        .collect();
        interfaces.sort();
        let providers = providers();
        Self {
            queries: (queries.into_iter())
                .map(|(query, count)| QueryCount {
                    input: providers.is_input(&query),
                    query,
                    ..count
                })
                .collect(),
            renewed,
            interfaces,
        }
    }
}

impl InterfaceChange {
    /// `None` for two that say the same: an answer may come back as it is.
    fn between(module: String, before: &Parts, now: &Parts) -> Option<Self> {
        if before.fingerprint() == now.fingerprint() {
            return None;
        }
        let values =
            |parts: &Parts| -> BTreeMap<String, _> { parts.values.iter().cloned().collect() };
        let types = before.rest != now.rest;
        let (before, now) = (values(before), values(now));
        let only = |these: &BTreeMap<String, _>, those: &BTreeMap<String, _>| {
            let mut names = these.keys().cloned().collect::<Vec<_>>();
            names.retain(|name| !those.contains_key(name));
            names
        };
        Some(Self {
            module,
            added: only(&now, &before),
            changed: (now.iter())
                .filter(|(name, value)| before.get(*name).is_some_and(|was| was != *value))
                .map(|(name, _)| name.clone())
                .collect(),
            removed: only(&before, &now),
            types,
        })
    }
}
