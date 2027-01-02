//! What the plan of an emission keeps of one module: which names its items
//! define and use, and what each needs of the program's runtime. A body edit
//! that keeps all of it leaves the plan, and every other module's code, alone.

use std::collections::HashMap;

use flick_backend::JavascriptEntry;
use flick_backend_support::bridge_select::{BridgeItem, Needs};
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_backend_support::reach::{self, Key};
use flick_ir::{Item, ItemKind, Module};
use serde::{Deserialize, Serialize};

use super::super::data::Data;
use crate::codegen::{Known, Maker, ReachModule, StubItem, makers, stub_items};

#[derive(Serialize, Deserialize)]
pub(super) struct Summary {
    /// The names the lists of an item index.
    pub keys: Vec<Key>,
    pub items: Vec<ItemSummary>,
    pub reexports: Vec<Key>,
    /// Every module the IR names.
    pub modules: Vec<String>,
    /// Its physical files, by physical module.
    pub files: Vec<(String, String)>,
    pub entries: Vec<JavascriptEntry>,
    pub release: Option<Release>,
}

/// What the plan of a release build asks besides.
#[derive(Serialize, Deserialize)]
pub(super) struct Release {
    /// The functions that may make arrays of a type parameter.
    pub makers: Vec<Maker>,
    /// Its bindings and constructors, and what the build gives for the foreign
    /// modules they name, when the evaluator may know some of them.
    pub primitives: Option<(Vec<Item>, Specifiers)>,
}

/// What a build gives for the foreign modules, by the name they are asked by.
type Specifiers = Vec<(String, String)>;

impl Release {
    pub(super) fn of(module: &Module, data: &Data) -> Self {
        let lang = Known::of(&data.program.lang);
        let known = ReviewedPrimitives::looks_at(&module.name, &lang);
        Self {
            makers: makers(&module.items),
            primitives: known.then(|| {
                let bound = |item: &&Item| {
                    matches!(item.kind, ItemKind::Foreign(_) | ItemKind::Constructor(_))
                };
                let rows = (data.foreign.iter()).map(|r| (r.spec.clone(), r.specifier.clone()));
                let items = module.items.iter().filter(bound).cloned();
                (items.collect(), rows.collect())
            }),
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct ItemSummary {
    defined: Vec<String>,
    service: Option<String>,
    constructor: Option<String>,
    uses: Vec<u32>,
    services: Vec<u32>,
    constructors: Vec<u32>,
    /// The top-level names its code names, in that order.
    globals: Vec<u32>,
    /// The name the choice of the bridge reaches it by.
    reached_as: Option<String>,
    /// Whether it is a value, which gets a stub when it reaches one.
    value: bool,
    /// Whether it needs the web family, the stream family, or crosses them.
    needs: (bool, bool, bool),
    /// The message of its stub, for a binding only the adapter has.
    missing: Option<String>,
}

/// Names in the order they are first met, each once.
#[derive(Default)]
struct Keys {
    keys: Vec<Key>,
    at: HashMap<Key, u32>,
}

impl Keys {
    fn indices(&mut self, names: Vec<Key>) -> Vec<u32> {
        let mut out = Vec::new();
        for name in names {
            let next = u32::try_from(self.keys.len()).expect("names of a module fit u32");
            let at = *self.at.entry(name).or_insert_with_key(|name| {
                self.keys.push(name.clone());
                next
            });
            if !out.contains(&at) {
                out.push(at);
            }
        }
        out
    }
}

impl Summary {
    pub(super) fn of(module: &Module, data: &Data) -> Self {
        let mut missing: HashMap<_, _> = stub_items(module, &data.foreign)
            .into_iter()
            .filter_map(|item| match item {
                StubItem::Missing(name, message) => Some((name, message)),
                StubItem::Reaches(..) => None,
            })
            .collect();
        let mut keys = Keys::default();
        let items = (module.items.iter().enumerate())
            .map(|(i, item)| item_summary(module, i, item, &mut keys, &mut missing))
            .collect();
        let mut reexports = Vec::new();
        ReachModule::reexports(module, &mut |key| reexports.push(key));
        let mut modules = Vec::new();
        module.each_referenced_module(&mut |name| {
            if !modules.iter().any(|m| m == name) {
                modules.push(name.to_owned());
            }
        });
        let facts = &data.facts[&module.name];
        Self {
            keys: keys.keys,
            items,
            reexports,
            modules,
            files: (facts.files.iter())
                .map(|f| (f.module.clone(), f.output.clone()))
                .collect(),
            entries: facts.entries.clone(),
            release: None,
        }
    }

    /// The items as the choice of the bridge reads them.
    pub(super) fn bridge_items(&self) -> Vec<Reached<'_>> {
        (self.items.iter())
            .map(|item| Reached {
                keys: &self.keys,
                item,
            })
            .collect()
    }

    /// The items that may need a stub.
    pub(super) fn stub_items(&self) -> Vec<StubItem> {
        let stub = |item: &ItemSummary| {
            let name = item.reached_as.clone()?;
            match &item.missing {
                Some(message) => Some(StubItem::Missing(name, message.clone())),
                None if item.value => {
                    let globals = names(&self.keys, &item.globals).collect();
                    Some(StubItem::Reaches(name, globals))
                }
                None => None,
            }
        };
        self.items.iter().filter_map(stub).collect()
    }
}

fn item_summary(
    module: &Module,
    at: usize,
    item: &Item,
    keys: &mut Keys,
    missing: &mut HashMap<String, String>,
) -> ItemSummary {
    let (mut uses, mut services, mut constructors) = (Vec::new(), Vec::new(), Vec::new());
    reach::uses(item, &mut uses);
    module.tags(at, &mut services, &mut constructors);
    let mut globals = Vec::new();
    BridgeItem::globals(item, &mut globals);
    let needs = BridgeItem::needs(item);
    ItemSummary {
        defined: reach::defined(item),
        service: ReachModule::service(module, at).map(str::to_owned),
        constructor: ReachModule::constructor(module, at).map(str::to_owned),
        uses: keys.indices(uses),
        services: keys.indices(services),
        constructors: keys.indices(constructors),
        globals: keys.indices(globals),
        reached_as: BridgeItem::name(item).map(str::to_owned),
        value: matches!(item.kind, ItemKind::Value { .. }),
        needs: (needs.web, needs.stream, needs.web_stream),
        missing: match &item.kind {
            ItemKind::Foreign(f) => missing.remove(&f.name),
            _ => None,
        },
    }
}

fn names<'a>(keys: &'a [Key], at: &'a [u32]) -> impl Iterator<Item = Key> + 'a {
    at.iter().filter_map(|&i| keys.get(i as usize).cloned())
}

/// An item with the names its lists index.
pub(super) struct Reached<'a> {
    keys: &'a [Key],
    item: &'a ItemSummary,
}

impl BridgeItem for Reached<'_> {
    fn needs(&self) -> Needs {
        let (web, stream, web_stream) = self.item.needs;
        Needs {
            web,
            stream,
            web_stream,
        }
    }

    fn name(&self) -> Option<&str> {
        self.item.reached_as.as_deref()
    }

    fn globals(&self, out: &mut Vec<Key>) {
        out.extend(names(self.keys, &self.item.globals));
    }
}

/// A summary with the name of its module.
pub(super) struct Named<'a> {
    pub name: &'a str,
    pub summary: Summary,
}

impl ReachModule for Named<'_> {
    fn name(&self) -> &str {
        self.name
    }

    fn items(&self) -> usize {
        self.summary.items.len()
    }

    fn reexports(&self, each: &mut dyn FnMut(Key)) {
        self.summary.reexports.iter().cloned().for_each(each);
    }

    fn defined(&self, item: usize) -> Vec<String> {
        self.summary.items[item].defined.clone()
    }

    fn service(&self, item: usize) -> Option<&str> {
        self.summary.items[item].service.as_deref()
    }

    fn constructor(&self, item: usize) -> Option<&str> {
        self.summary.items[item].constructor.as_deref()
    }

    fn uses(&self, item: usize, out: &mut Vec<Key>) {
        out.extend(names(&self.summary.keys, &self.summary.items[item].uses));
    }

    fn tags(&self, item: usize, services: &mut Vec<Key>, ctors: &mut Vec<Key>) {
        let item = &self.summary.items[item];
        services.extend(names(&self.summary.keys, &item.services));
        ctors.extend(names(&self.summary.keys, &item.constructors));
    }
}
