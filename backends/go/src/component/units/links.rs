//! The names of a program over the summaries of its modules.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_backend_support::reach::Key;
use serde::{Deserialize, Serialize};

use super::summary::{Part, Summary};

/// One module of the program.
#[derive(Serialize, Deserialize)]
pub(super) struct Member {
    pub name: String,
    pub own: bool,
    /// Whether the summary is that of the code which is compiled.
    pub ready: bool,
    /// The names of a release build's module that the program did not reach
    /// before it was optimized: their code is not prepared.
    pub idle: Vec<String>,
    /// None of a module no code can see.
    pub summary: Option<Summary>,
}

impl Member {
    /// The summary of a module that something names.
    pub(super) fn summary(&self) -> &Summary {
        (self.summary.as_ref()).expect("names are found in modules with a summary")
    }

    /// The names with code among the items that are not `reached`.
    pub(super) fn idle_but(&self, reached: &BTreeSet<usize>) -> Vec<String> {
        let items = self.summary().items.iter().enumerate();
        let idle = items.filter(|(i, item)| !reached.contains(i) && !item.foreign);
        idle.flat_map(|(_, item)| item.defined.iter().cloned())
            .collect()
    }

    /// Whether the code of all `items` is the one which is compiled.
    pub(super) fn is_ready_for(&self, items: &BTreeSet<usize>) -> bool {
        let mut names = items.iter().flat_map(|&i| &self.summary().items[i].defined);
        self.ready && (self.idle.is_empty() || !names.any(|name| self.idle.contains(name)))
    }
}

/// The items of a program by module.
pub(super) type Items = BTreeMap<usize, BTreeSet<usize>>;

/// The names of the modules over the whole program.
pub(super) struct Links<'a> {
    members: &'a [Member],
    /// The module and the item of each top-level name.
    pub index: HashMap<Key, (usize, usize)>,
    places: HashMap<&'a str, usize>,
}

impl<'a> Links<'a> {
    pub(super) fn new(members: &'a [Member]) -> Self {
        let mut index = HashMap::new();
        let mut places = HashMap::new();
        for (at, member) in members.iter().enumerate() {
            let Some(summary) = &member.summary else {
                continue;
            };
            places.insert(member.name.as_str(), at);
            for (i, item) in summary.items.iter().enumerate() {
                for name in &item.defined {
                    index.insert((member.name.clone(), name.clone()), (at, i));
                }
            }
        }
        Self {
            members,
            index,
            places,
        }
    }

    /// Where the names `keys` of module `at` are defined.
    fn defined(&self, at: usize, keys: &[u32]) -> impl Iterator<Item = (usize, usize)> {
        let names = &self.members[at].summary().keys;
        (keys.iter()).filter_map(|&key| self.index.get(&names[key as usize]).copied())
    }

    /// The items the code of `item` names.
    pub(super) fn used_by(&self, (at, i): (usize, usize)) -> impl Iterator<Item = (usize, usize)> {
        self.defined(at, &self.members[at].summary().items[i].uses)
    }

    /// The items `main` reaches, or `None` when one of them names a module the
    /// program does not have.
    pub(super) fn reached(&self, main: (usize, usize)) -> Option<Items> {
        let mut reached = Items::new();
        let mut pending = vec![main];
        while let Some((at, i)) = pending.pop() {
            if !reached.entry(at).or_default().insert(i) {
                continue;
            }
            let summary = self.members[at].summary();
            let uses = &summary.items[i].uses;
            let mut modules = uses.iter().map(|&key| &summary.keys[key as usize].0);
            if modules.any(|module| !self.places.contains_key(module.as_str())) {
                return None;
            }
            pending.extend(self.defined(at, uses));
        }
        Some(reached)
    }

    /// `main` and what its outline names, and those name in turn.
    pub(super) fn named_by(&self, main: (usize, usize)) -> HashSet<(usize, usize)> {
        let mut named = HashSet::new();
        let mut pending = vec![main];
        while let Some((at, i)) = pending.pop() {
            if named.insert((at, i)) {
                let outline = &self.members[at].summary().items[i].outline;
                pending.extend(self.defined(at, &outline.keys));
            }
        }
        named
    }

    /// The `modules` and those they name, and those name in turn.
    pub(super) fn around(&self, modules: impl Iterator<Item = usize>) -> HashSet<usize> {
        let mut pending: Vec<usize> = modules.collect();
        let mut seen = HashSet::new();
        while let Some(at) = pending.pop() {
            if seen.insert(at) {
                let summary = self.members[at].summary();
                let named = summary.named.iter().map(|&m| &summary.modules[m as usize]);
                pending.extend(named.filter_map(|m| self.places.get(m.as_str())));
            }
        }
        seen
    }

    /// The other modules the code of module `at` may read when its `items` are
    /// reached, each with its items: those they name, and those these name in
    /// turn, with the declarations of their modules.
    pub(super) fn visible(&self, at: usize, items: &BTreeSet<usize>) -> Items {
        let own = self.members[at].summary();
        let mut seen = Items::new();
        let mut pending: Vec<(usize, &[u32], &[u32])> = vec![(at, &[], &own.named)];
        pending.extend(items.iter().map(|&i| (at, &*own.items[i].uses, &[][..])));
        while let Some((from, keys, modules)) = pending.pop() {
            let names = &self.members[from].summary().modules;
            let modules = (modules.iter())
                .filter_map(|&module| self.places.get(names[module as usize].as_str()))
                .map(|&m| (m, None));
            let keys = self.defined(from, keys).map(|(m, i)| (m, Some(i)));
            for (m, item) in modules.chain(keys).filter(|&(m, _)| m != at) {
                let module = self.members[m].summary();
                let mut follow = |part: &'a Part| pending.push((m, &part.keys, &part.modules));
                let kept = seen.entry(m).or_insert_with(|| {
                    follow(&module.declarations);
                    let items = module.items.iter().enumerate();
                    let constructors = items.filter(|(_, item)| item.constructor);
                    constructors
                        .inspect(|(_, item)| follow(&item.outline))
                        .map(|(i, _)| i)
                        .collect()
                });
                if let Some(i) = item
                    && kept.insert(i)
                {
                    follow(&module.items[i].outline);
                }
            }
        }
        seen
    }
}
