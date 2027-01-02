//! What the plan of an emission keeps of one module: its outline, encoded item
//! by item as the plan hands it to other modules, and the names each part uses.

use std::collections::HashMap;
use std::hash::Hash;
use std::mem;

use flick_backend_support::reach::{self, Key};
use flick_ir::{Item, ItemKind, Module};
use serde::{Deserialize, Serialize};
use serde_bytes::ByteBuf;

use super::encode;
use crate::codegen::may_spawn;
use crate::codegen::outline::outline;
use crate::codegen::packages::go_code;

#[derive(Serialize, Deserialize)]
pub(super) struct Summary {
    /// The top-level names and the modules the lists index.
    pub keys: Vec<Key>,
    pub modules: Vec<String>,
    /// The modules its whole IR names.
    pub named: Vec<u32>,
    /// The outline without its items.
    pub declarations: Part,
    pub items: Vec<ItemSummary>,
    /// Whether it brings Go code of its own, in its text or in a file.
    pub go_code: bool,
}

/// An encoded part of an outline and what it names.
#[derive(Serialize, Deserialize)]
pub(super) struct Part {
    pub code: ByteBuf,
    pub keys: Vec<u32>,
    pub modules: Vec<u32>,
}

#[derive(Serialize, Deserialize)]
pub(super) struct ItemSummary {
    pub defined: Vec<String>,
    /// The top-level names it uses, those the outline leaves out too.
    pub uses: Vec<u32>,
    /// Whether it is a constructor, which belongs to the declarations.
    pub constructor: bool,
    /// Whether it is a foreign binding, which the plan looks at.
    pub foreign: bool,
    /// Whether a program that reaches it may run more than one fiber.
    pub spawns: bool,
    pub outline: Part,
}

/// Values in the order they are first met, each once.
struct Table<T>(HashMap<T, u32>);

impl<T: Eq + Hash> Table<T> {
    fn indices(&mut self, values: impl IntoIterator<Item = T>) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        for value in values {
            let next = u32::try_from(self.0.len()).expect("the names of a module fit u32");
            out.push(*self.0.entry(value).or_insert(next));
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn values(self) -> Vec<T> {
        let mut values: Vec<_> = self.0.into_iter().collect();
        values.sort_unstable_by_key(|&(_, at)| at);
        values.into_iter().map(|(value, _)| value).collect()
    }
}

struct Names {
    keys: Table<Key>,
    modules: Table<String>,
}

impl Names {
    fn uses(&mut self, item: &Item) -> Vec<u32> {
        let mut uses = Vec::new();
        reach::uses(item, &mut uses);
        self.keys.indices(uses)
    }

    fn named(&mut self, module: &Module) -> Vec<u32> {
        let mut named = Vec::new();
        module.each_referenced_module(&mut |name| named.push(name.to_owned()));
        self.modules.indices(named)
    }
}

impl Summary {
    /// Of a module as it is, or with the instances of a `release` build.
    pub(super) fn of(module: Module, release: bool) -> Self {
        let mut names = Names {
            keys: Table(HashMap::new()),
            modules: Table(HashMap::new()),
        };
        let whole = names.named(&module);
        let go_code = go_code(&module);
        let uses: Vec<_> = (module.items.iter())
            .map(|item| (names.uses(item), may_spawn(item)))
            .collect();
        let mut declarations = outline(module, release);
        let outlines = mem::take(&mut declarations.items);
        let mut alone = Module {
            types: vec![],
            ..declarations.clone()
        };
        let items = (uses.into_iter().zip(outlines))
            .map(|((uses, spawns), outline)| ItemSummary {
                defined: reach::defined(&outline),
                uses,
                constructor: matches!(outline.kind, ItemKind::Constructor(_)),
                foreign: matches!(outline.kind, ItemKind::Foreign(_)),
                spawns,
                outline: item_part(outline, &mut alone, &mut names),
            })
            .collect();
        Self {
            named: whole,
            go_code,
            declarations: Part {
                code: ByteBuf::from(encode(&declarations)),
                keys: vec![],
                modules: names.named(&declarations),
            },
            items,
            keys: names.keys.values(),
            modules: names.modules.values(),
        }
    }
}

/// `alone` is the module without anything: what an item names is asked of one.
fn item_part(item: Item, alone: &mut Module, names: &mut Names) -> Part {
    let keys = names.uses(&item);
    let code = ByteBuf::from(encode(&item));
    alone.items = vec![item];
    Part {
        code,
        keys,
        modules: names.named(alone),
    }
}
