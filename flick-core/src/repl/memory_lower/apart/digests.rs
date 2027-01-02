//! Digests of what a module tells the others, by the names they ask for.
//! While those a module read stay the same, so does what was made from them.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use flick_backend_support::specialize::apart::ModuleIndex;
use flick_backend_support::{opt, reach};
use flick_ir::{Exports, FileId, FileMap, InFiles, Item, ItemKind, Module};
use serde::{Deserialize, Serialize};

use crate::opt::perceus::apart::Part;
use crate::project::{Compiled, ModuleIr};

/// The digests of a module, each part of a name by itself.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Digests(BTreeMap<String, [u64; 3]>);

fn digest(part: &impl Serialize) -> u64 {
    let json = serde_json::to_vec(part).expect("the IR as JSON");
    short(blake3::hash(&json).as_bytes())
}

/// The first bytes of a digest.
pub fn short(digest: &[u8; 32]) -> u64 {
    let (first, _) = digest.split_first_chunk().expect("32 bytes");
    u64::from_le_bytes(*first)
}

impl Digests {
    /// That of a `part` of `name`; the same for all that the module does not
    /// have.
    pub fn of(&self, name: &str, part: Part) -> u64 {
        self.0.get(name).map_or(0, |known| known[part as usize])
    }

    /// One digest of them all, with or without those of the code.
    pub fn all(&self, code: bool) -> u64 {
        let parts = if code { 3 } else { 2 };
        let known = self.0.iter().map(|(name, known)| (name, &known[..parts]));
        digest(&known.collect::<Vec<_>>())
    }

    fn set(&mut self, name: &str, part: Part, digest: u64) {
        self.0.entry(name.to_owned()).or_default()[part as usize] = digest;
    }

    /// What `exports` tell of who owns the arguments of a function.
    pub fn of_exports(exports: &Exports) -> Self {
        let mut all = Self::default();
        for value in &exports.values {
            if let Some(known) = &value.ownership {
                all.set(&value.name, Part::Ownership, digest(known));
            }
        }
        all
    }

    /// What the specializer and the lowering of other modules look at in
    /// `module`, which the optimizer is done with.
    pub(super) fn of_optimized(module: &ModuleIr, index: &ModuleIndex<'_>) -> Self {
        let mut all = Self::of_exports(module.exports());
        let files = numbered(module.files());
        for name in index.names() {
            let head = digest(&InFiles {
                part: &index.head(module.name(), name),
                files: &files,
            });
            all.set(name, Part::Head, head);
        }
        for item in &module.items {
            let item_digest = digest(&InFiles {
                part: item,
                files: &files,
            });
            for name in names(item) {
                let head = all.of(&name, Part::Head);
                all.set(&name, Part::Code, digest(&(head, item_digest)));
            }
        }
        all
    }

    /// What the optimizer looks at in `module` while it works on another one:
    /// a head is the whole definition but for its place in the file, which
    /// only the code says.
    pub fn of_source(module: &Compiled) -> Self {
        let mut exported = HashMap::new();
        let mut is_exported = |name: &str| {
            if let Some(known) = exported.get(name) {
                return *known;
            }
            let known = module.interface.exports_runtime_value(name);
            exported.insert(name.to_owned(), known);
            known
        };
        let ir: &Module = &module.ir;
        let values: HashMap<&str, _> = (ir.exports.values.iter().rev())
            .map(|value| (value.name.as_str(), &value.projection))
            .collect();
        let sensitive: BTreeSet<&str> = (module.ir.foreign_items())
            .filter(|(_, foreign)| opt::is_sensitive_foreign(foreign))
            .map(|(_, foreign)| foreign.name.as_str())
            .collect();
        let mut all = Self::default();
        for name in module.interface.runtime_values() {
            if is_exported(&name) {
                all.set(&name, Part::Head, 1);
                all.set(&name, Part::Code, 1);
            }
        }
        let files = numbered(module.ir.files());
        for item in &ir.items {
            let mut used = Vec::new();
            reach::uses(item, &mut used);
            // whether a copy in another module can reach what it uses here
            let used: BTreeSet<_> = (used.into_iter())
                .filter(|(owner, _)| *owner == ir.name)
                .map(|(_, name)| {
                    let linkable = is_exported(&name) || values.contains_key(name.as_str());
                    let is_sensitive = sensitive.contains(name.as_str());
                    (name, linkable, is_sensitive)
                })
                .collect();
            let start = item.span.start;
            let item_digest = digest(&InFiles {
                part: &placed_at_start(item),
                files: &files,
            });
            for name in names(item) {
                let projection = values.get(name.as_str());
                let head = digest(&(item_digest, &used, is_exported(&name), projection));
                // a type and its constructor may share a name
                let head = digest(&(head, all.of(&name, Part::Head)));
                all.set(&name, Part::Head, head);
                all.set(&name, Part::Code, digest(&(head, start)));
            }
        }
        all
    }
}

/// `item` as if it began its file.
fn placed_at_start(item: &Item) -> Item {
    let mut item = item.clone();
    let start = item.span.start;
    item.each_span_mut(&mut |span| {
        span.start = span.start.wrapping_sub(start);
        span.end = span.end.wrapping_sub(start);
    });
    if let ItemKind::Instance { info, .. } = &mut item.kind {
        let (from, to) = info.span;
        info.span = (from.wrapping_sub(start), to.wrapping_sub(start));
    }
    item
}

/// The names that `item` defines, also those of constructors.
fn names(item: &Item) -> Vec<String> {
    match &item.kind {
        ItemKind::Constructor(constructor) => vec![constructor.name.clone()],
        _ => reach::defined(item),
    }
}

/// The numbers that `files` have in the order they are listed.
fn numbered(files: Vec<FileId>) -> FileMap {
    FileMap::Map(files.into_iter().zip((0..).map(FileId::new)).collect())
}
