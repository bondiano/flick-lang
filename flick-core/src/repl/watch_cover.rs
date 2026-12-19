//! What a watch's value was computed from, so a refresh after an accepted
//! reload can carry forward the value of a watch no edit reached. The
//! coverage is the watch's forward closure over the accepted revision: the
//! values, instances and dictionaries, and foreign declarations its value
//! reaches, each fingerprinted with source positions erased. It is complete
//! only while no type-level declaration changed, no loaded module or
//! session phrase gained or lost a name (that can change what the watch's
//! own names resolve to), and the closure reaches no module attached
//! without source; otherwise every watch is recomputed. Modules outside the
//! loaded ones are built in and cannot change during a session.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hasher};
use std::io;
use std::sync::Arc;

use flick_ir::{Exports, Initialization};
use serde::Serialize;

use super::Session;
use super::deps::{each_reference, item_names};
use super::project_load::LoadedModuleState;
use super::view::{CheckedView, view_items};
use crate::iface::Namespace;
use crate::ir::{Item, Module};
use crate::project::Compilation;
use crate::source::{FileId, Span};

/// The names and type-level declarations in scope at one moment.
#[derive(Debug, PartialEq, Eq)]
struct ScopePrint {
    modules: BTreeMap<String, ModulePrint>,
    session: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ModulePrint {
    names: u64,
    types: u64,
}

/// What one calculation of a watch read.
#[derive(Debug)]
pub struct WatchCover {
    scope: Arc<ScopePrint>,
    reached: BTreeMap<(String, String), u64>,
    attached: Option<String>,
}

/// What a refresh does with a watch whose last calculation gave a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchRefresh {
    /// Nothing its value was computed from changed.
    Carry,
    /// A definition its value reaches changed or is gone.
    Rerun,
    /// Coverage is not complete, for this reason: recompute every watch.
    Uncertain(String),
}

/// The fingerprints of one accepted revision, read once per refresh.
pub struct RevisionPrints {
    scope: Arc<ScopePrint>,
    defs: HashMap<(String, String), Option<u64>>,
    index: HashMap<String, HashMap<String, usize>>,
}

impl Session {
    /// Starts reading the fingerprints of the accepted revision.
    #[must_use]
    pub fn revision_prints(&self) -> RevisionPrints {
        let modules = (self.loaded_modules.iter())
            .map(|(name, state)| (name.clone(), module_print(state)))
            .collect();
        let names: Vec<String> = (self.scope.names.keys())
            .map(|(space, name)| format!("{space:?} {name}"))
            .collect();
        let session = fingerprint(&(names, &self.scope.modules, &self.active_module));
        RevisionPrints {
            scope: Arc::new(ScopePrint { modules, session }),
            defs: HashMap::new(),
            index: HashMap::new(),
        }
    }

    /// The coverage of a calculation of `view` at the accepted revision.
    #[must_use]
    pub fn watch_cover(&self, view: &CheckedView, prints: &mut RevisionPrints) -> WatchCover {
        self.cover_of(&view.compilation, None, prints)
    }

    /// The coverage of `entry` of a view module (all of it when `None`).
    pub(super) fn cover_of(
        &self,
        compilation: &Compilation,
        entry: Option<&str>,
        prints: &mut RevisionPrints,
    ) -> WatchCover {
        let mut cover = WatchCover {
            scope: Arc::clone(&prints.scope),
            reached: BTreeMap::new(),
            attached: None,
        };
        let mut todo = Vec::new();
        for item in view_items(compilation, entry) {
            each_reference(item, &mut |_, m, n| todo.push((m.to_owned(), n.to_owned())));
        }
        let mut seen = BTreeSet::new();
        while let Some(def) = todo.pop() {
            if def.0.starts_with("Repl.") || !seen.insert(def.clone()) {
                continue;
            }
            let Some(state) = self.loaded_modules.get(&def.0) else {
                continue;
            };
            if state.attached {
                cover.attached.get_or_insert_with(|| def.0.clone());
                continue;
            }
            // a constructor or a service is a type-level declaration
            let Some(item) = self.def_item(&def.0, &def.1, prints) else {
                continue;
            };
            each_reference(item, &mut |_, m, n| todo.push((m.to_owned(), n.to_owned())));
            if let Some(print) = self.def_print(&def.0, &def.1, prints) {
                cover.reached.insert(def, print);
            }
        }
        cover
    }

    /// Whether the value `cover` describes still holds at the accepted
    /// revision `prints` reads.
    #[must_use]
    pub fn watch_refresh(&self, cover: &WatchCover, prints: &mut RevisionPrints) -> WatchRefresh {
        if let Some(module) = &cover.attached {
            return WatchRefresh::Uncertain(format!(
                "a watch reaches `{module}`, which is attached without source"
            ));
        }
        if let Some(reason) = scope_change(&cover.scope, &prints.scope) {
            return WatchRefresh::Uncertain(reason);
        }
        for ((module, name), print) in &cover.reached {
            if self.def_print(module, name, prints) != Some(*print) {
                return WatchRefresh::Rerun;
            }
        }
        WatchRefresh::Carry
    }

    fn def_item(&self, module: &str, name: &str, prints: &mut RevisionPrints) -> Option<&Item> {
        let items = &self.loaded_modules.get(module)?.ir.items;
        let index = prints.index.entry(module.to_owned()).or_insert_with(|| {
            let mut index = HashMap::new();
            for (at, item) in items.iter().enumerate() {
                for name in item_names(item) {
                    index.insert(name, at);
                }
            }
            index
        });
        Some(&items[*index.get(name)?])
    }

    /// The fingerprint of the definition of `name` in `module`: its item
    /// with positions erased, and its declared type.
    fn def_print(&self, module: &str, name: &str, prints: &mut RevisionPrints) -> Option<u64> {
        let key = (module.to_owned(), name.to_owned());
        if let Some(print) = prints.defs.get(&key) {
            return *print;
        }
        let print = self.def_item(module, name, prints).map(|item| {
            let scheme = (self.loaded_modules.get(module))
                .and_then(|state| state.declarations.find(Namespace::Value, name))
                .and_then(|export| export.scheme.as_ref());
            fingerprint(&(erase_positions(item), scheme))
        });
        prints.defs.insert(key, print);
        print
    }
}

fn module_print(state: &LoadedModuleState) -> ModulePrint {
    let exports = &state.declarations.exports;
    let names: BTreeSet<_> = (exports.iter())
        .map(|e| (e.entity.namespace, &e.entity.name))
        .collect();
    let mut declared: Vec<_> = (exports.iter())
        .filter(|e| e.entity.namespace != Namespace::Value)
        .cloned()
        .collect();
    for export in &mut declared {
        export.at = None;
    }
    let mut preambles = state.ir.preambles.clone();
    for preamble in &mut preambles {
        preamble.span = nowhere();
    }
    let ir = &state.ir;
    ModulePrint {
        names: fingerprint(&names),
        types: fingerprint(&(declared, &ir.types, &ir.records, preambles)),
    }
}

fn scope_change(before: &ScopePrint, now: &ScopePrint) -> Option<String> {
    for (module, was) in &before.modules {
        let reason = match now.modules.get(module) {
            None => format!("`{module}` is no longer loaded"),
            Some(is) if is.types != was.types => format!(
                "a type, constructor, class, effect or service declaration of `{module}` changed"
            ),
            Some(is) if is.names != was.names => format!("`{module}` gained or lost a name"),
            Some(_) => continue,
        };
        return Some(reason);
    }
    if let Some(module) = now
        .modules
        .keys()
        .find(|m| !before.modules.contains_key(*m))
    {
        return Some(format!("`{module}` is newly loaded"));
    }
    (before.session != now.session)
        .then(|| "a session phrase or import changed the names in scope".to_owned())
}

fn nowhere() -> Span {
    Span {
        file: FileId::default(),
        start: 0,
        end: 0,
    }
}

fn erase_positions(item: &Item) -> Item {
    let mut module = Module {
        name: String::new(),
        items: vec![item.clone()],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    module.each_span_mut(&mut |span| *span = nowhere());
    module.items.pop().expect("the item just added")
}

/// A hash of `value`'s serialized form, stable within one process.
fn fingerprint(value: &impl Serialize) -> u64 {
    struct Feed(DefaultHasher);
    impl io::Write for Feed {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0.write(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut feed = Feed(DefaultHasher::new());
    serde_json::to_writer(&mut feed, value).expect("IR serializes");
    feed.0.finish()
}
