//! Which modules are checked before another one. A run without a graph shows a
//! check only those, so one with a graph shows it no others.

use super::facts::SEP;
use super::look::path_key;
use super::{Checking, Loaded};
use crate::query::{Fingerprint, Kind, Query, Reads, Stopped};
use crate::resolve::Import;

/// What a module imports, also inside its declarations and unwritten.
pub(super) fn imports(loaded: &Loaded) -> impl Iterator<Item = &Import> {
    let syntax = &loaded.syntax;
    (syntax.imports.iter())
        .chain(&syntax.inline_imports)
        .chain(&syntax.implicit)
}

impl<'a> Checking<'a> {
    /// Whether the module `name` is checked before the one at `path`. One
    /// that the run did not load from its source always is.
    pub(super) fn is_before(&self, name: &str, path: &str) -> bool {
        let level = |i: usize| self.known.level[i];
        (self.by_name.get(name)).is_none_or(|&i| level(i) < level(self.known.by_path[path]))
    }

    /// The imports of a module that are not checked before it: those the
    /// loader found no module for, which an application made later.
    pub(super) fn late<'l>(&self, loaded: &'l Loaded) -> Vec<&'l str> {
        let path = path_key(loaded);
        imports(loaded)
            .map(|import| import.module.as_str())
            .filter(|name| !self.is_before(name, &path))
            .collect()
    }
}

/// Whether the module of a name is there before the one at a path is
/// checked, which looks it up without an import of it.
pub(super) struct Before;

impl<'a> Query<Checking<'a>> for Before {
    type Value = bool;
    const NAME: &'static str = "before";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Reads<'_, Checking<'a>>, key: &str) -> Result<bool, Stopped> {
        let (name, reader) = key.split_once(SEP).expect("a name and a path");
        Ok(reads.context.is_before(name, reader))
    }

    fn fingerprint(value: &bool) -> Option<Fingerprint> {
        Some(Fingerprint::of(&[u8::from(*value)]))
    }
}
