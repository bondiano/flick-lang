//! What environment preflight reads of the built-in modules, apart from their
//! IR: for each item, the names it defines, its foreign binding, and the uses
//! its bodies make, in their order. Preflight reports a use reached through a
//! built-in item at the user's span that reached it, and checks no gated
//! service of one, so these are all it needs. An editor keeps this summary
//! instead of the whole lowered standard library.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use serde::{Deserialize, Serialize};

use super::gated::needs_adapter;
use super::refs::{Reference, collect_item_references};
use crate::ir::{ItemKind, Module, reach};
use crate::source::Span;
use crate::types::ConName;

/// The built-in modules as preflight reads them.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct BuiltinPreflight {
    items: Vec<BuiltinItem>,
    #[serde(skip)]
    index: OnceLock<HashMap<(ConName, ConName), usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct BuiltinItem {
    module: ConName,
    names: Box<[ConName]>,
    foreign: Option<BuiltinForeign>,
    uses: Box<[BuiltinUse]>,
}

/// A foreign binding: the name it shows, and whether only the Effect adapter
/// implements it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct BuiltinForeign {
    shown: ConName,
    adapter: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
enum BuiltinUse {
    Value((ConName, ConName)),
    Module { module: ConName, symbol: ConName },
    Constructor { module: ConName, symbol: ConName },
}

fn shared(key: &reach::Key) -> (ConName, ConName) {
    (key.0.as_str().into(), key.1.as_str().into())
}

impl BuiltinPreflight {
    /// The summary of the lowered built-in `modules`.
    pub fn of<'a>(modules: impl IntoIterator<Item = &'a Module>) -> Self {
        let mut items = Vec::new();
        for module in modules {
            for item in &module.items {
                let mut refs = Vec::new();
                collect_item_references(item, false, None, 0, None, &mut refs);
                let foreign = match &item.kind {
                    ItemKind::Foreign(f) => Some(BuiltinForeign {
                        shown: f.source_name.as_ref().unwrap_or(&f.name).as_str().into(),
                        adapter: needs_adapter(f),
                    }),
                    _ => None,
                };
                let uses = (refs.into_iter())
                    .map(|r| match r {
                        Reference::Value { key, .. } => BuiltinUse::Value(shared(&key)),
                        Reference::Constructor { module, symbol, .. } => BuiltinUse::Constructor {
                            module: module.as_str().into(),
                            symbol: symbol.as_str().into(),
                        },
                        Reference::ModuleOnly { module, symbol, .. } => BuiltinUse::Module {
                            module: module.as_str().into(),
                            symbol: symbol.as_str().into(),
                        },
                    })
                    .collect();
                items.push(BuiltinItem {
                    module: module.name.as_str().into(),
                    names: (reach::defined(item).iter())
                        .map(|name| name.as_str().into())
                        .collect(),
                    foreign,
                    uses,
                });
            }
        }
        Self {
            items,
            index: OnceLock::new(),
        }
    }

    /// The summary of the modules `names`, in that order: `modules` lowered
    /// again, and the others as they are here.
    #[must_use]
    pub fn with<'a>(
        self,
        names: impl Iterator<Item = &'a str>,
        modules: impl Iterator<Item = &'a Module> + Clone,
    ) -> Self {
        let mut items: HashMap<ConName, Vec<BuiltinItem>> = HashMap::new();
        for item in self.items {
            items.entry(item.module).or_default().push(item);
        }
        for module in modules.clone() {
            items.remove(&ConName::from(module.name.as_str()));
        }
        for item in Self::of(modules).items {
            items.entry(item.module).or_default().push(item);
        }
        Self {
            items: names
                .filter_map(|name| items.remove(&ConName::from(name)))
                .flatten()
                .collect(),
            index: OnceLock::new(),
        }
    }

    /// The built-in item that defines `key`.
    pub(super) fn find(&self, key: &reach::Key) -> Option<usize> {
        let index = self.index.get_or_init(|| {
            let mut out = HashMap::new();
            for (at, item) in self.items.iter().enumerate() {
                for name in &item.names {
                    out.insert((item.module, *name), at);
                }
            }
            out
        });
        index.get(&shared(key)).copied()
    }

    /// The name the foreign binding of item `at` shows, if it is one.
    pub(super) fn foreign_name(&self, at: usize) -> Option<&str> {
        self.items[at].foreign.as_ref().map(|f| f.shown.as_str())
    }

    /// Whether item `at` is a foreign binding only the Effect adapter
    /// implements.
    pub(super) fn needs_adapter(&self, at: usize) -> bool {
        self.items[at].foreign.as_ref().is_some_and(|f| f.adapter)
    }

    /// The items of the modules that are not `unavailable`.
    pub(super) fn available(&self, unavailable: &HashSet<String>) -> Vec<usize> {
        let available = |at: &usize| !unavailable.contains(self.items[*at].module.as_str());
        (0..self.items.len()).filter(available).collect()
    }

    /// The names item `at` defines.
    pub(super) fn names(&self, at: usize) -> impl Iterator<Item = (ConName, ConName)> {
        let item = &self.items[at];
        item.names.iter().map(|&name| (item.module, name))
    }

    /// Whether item `at` uses an `unavailable` module or a `tainted` name.
    pub(super) fn is_tainted(
        &self,
        at: usize,
        unavailable: &HashSet<String>,
        tainted: &HashSet<(ConName, ConName)>,
        unsupported: &HashSet<ConName>,
    ) -> bool {
        self.items[at].uses.iter().any(|used| match used {
            BuiltinUse::Value(key) => unavailable.contains(key.0.as_str()) || tainted.contains(key),
            BuiltinUse::Module { module, .. } => unavailable.contains(module.as_str()),
            BuiltinUse::Constructor { module, symbol } => {
                unavailable.contains(module.as_str()) || unsupported.contains(symbol)
            }
        })
    }

    /// The uses of item `at`, each at `origin`, the span that reached it. The
    /// services its handlers cover do not matter: no built-in item reaches a
    /// user item, the only kind whose gated services preflight checks.
    pub(super) fn uses(&self, at: usize, origin: Option<Span>, covered: u64) -> Vec<Reference> {
        (self.items[at].uses.iter())
            .map(|u| match u {
                BuiltinUse::Value(key) => Reference::Value {
                    key: (key.0.as_str().to_owned(), key.1.as_str().to_owned()),
                    span: origin,
                    covered,
                },
                BuiltinUse::Constructor { module, symbol } => Reference::Constructor {
                    module: module.as_str().to_owned(),
                    symbol: symbol.as_str().to_owned(),
                    span: origin,
                },
                BuiltinUse::Module { module, symbol } => Reference::ModuleOnly {
                    module: module.as_str().to_owned(),
                    symbol: symbol.as_str().to_owned(),
                    span: origin,
                },
            })
            .collect()
    }
}

#[cfg(test)]
#[path = "builtin_tests.rs"]
mod tests;
