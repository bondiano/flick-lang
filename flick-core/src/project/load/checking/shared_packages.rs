//! Where the first run of a project starts from: what other projects found of
//! the packages it shares with them.

use std::collections::{BTreeMap, BTreeSet};

use super::stored::ModuleStore;
use super::{Checking, Root};
use crate::project::packages::Packages;
use crate::query::Graph;

/// How many directories of packages the store tells the users of.
const MOST: usize = 256;

/// The packages of a project that no checksum pins, and which projects had
/// them first.
pub(super) struct SharedPackages {
    name: String,
    dirs: BTreeSet<String>,
    /// The name of the graph of a project by the directory of a package.
    users: BTreeMap<String, String>,
}

/// The graph `store` keeps under `name`.
pub(super) fn load(store: &ModuleStore, name: &str) -> Option<Graph> {
    Graph::restore(&(store.load)(name)?)
}

impl SharedPackages {
    pub(super) fn new(checking: &Checking<'_>, store: &ModuleStore, packages: &Packages) -> Self {
        let loaded: BTreeSet<&str> = (checking.modules.iter())
            .filter(|module| !checking.precompiled.saves(&module.root))
            .filter_map(|module| match &module.root {
                Root::Package(package) => Some(package.as_str()),
                _ => None,
            })
            .collect();
        let dirs = (packages.libraries())
            .filter(|(package, _, _)| loaded.contains(package))
            .map(|(_, dir, _)| dir.to_string_lossy().into_owned())
            .collect();
        let name = checking.kind_of_check(store, "users of packages");
        let users = (store.load)(&name)
            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
            .unwrap_or_default();
        Self { name, dirs, users }
    }

    /// What the users of the packages found, of them and of all else.
    pub(super) fn graph(&self, store: &ModuleStore) -> Graph {
        let users: BTreeSet<&String> = (self.dirs.iter())
            .filter_map(|dir| self.users.get(dir))
            .collect();
        let mut graphs = users.into_iter().filter_map(|name| load(store, name));
        let mut all = graphs.next().unwrap_or_default();
        graphs.for_each(|graph| all.adopt(graph));
        all
    }

    /// Tells later projects of the graph `name` of this one.
    pub(super) fn tell(mut self, store: &ModuleStore, name: &str) {
        if self.dirs.is_empty() {
            return;
        }
        if self.users.len() + self.dirs.len() > MOST {
            self.users.clear();
        }
        (self.users).extend(self.dirs.into_iter().map(|dir| (dir, name.to_owned())));
        if let Ok(bytes) = serde_json::to_vec(&self.users) {
            (store.save)(&self.name, &bytes);
        }
    }
}
