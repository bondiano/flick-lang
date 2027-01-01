//! What the projects that take a package from a directory share: the answers
//! about its modules, in a graph of its own.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

use super::queries::{CHECKED, LOWERED, by_path};
use super::stored::ModuleStore;
use super::{Checking, Root};
use crate::project::packages::Packages;
use crate::query::Graph;

/// The start of the names of these graphs.
pub const PACKAGE_GRAPH: &str = "package-";

/// The packages of a run that no checksum pins.
pub(super) struct SharedPackages(Vec<Shared>);

struct Shared {
    /// What the store calls its graph.
    graph: String,
    dir: PathBuf,
    /// The names of its modules in this run.
    modules: HashSet<String>,
}

/// The graph `store` keeps under `name`.
pub(super) fn load(store: &ModuleStore, name: &str) -> Option<Graph> {
    Graph::restore(&(store.load)(name)?)
}

impl Shared {
    /// Whether the answer of `query` for `key` is about the package.
    fn owns(&self, query: &str, key: &str) -> bool {
        if by_path(query) {
            Path::new(key).starts_with(&self.dir)
        } else {
            self.modules.contains(key)
        }
    }
}

impl SharedPackages {
    pub(super) fn new(checking: &Checking<'_>, store: &ModuleStore, packages: &Packages) -> Self {
        let mut loaded: BTreeMap<&str, HashSet<String>> = BTreeMap::new();
        for module in checking.modules {
            if let Root::Package(package) = &module.root
                && !checking.precompiled.saves(&module.root)
            {
                (loaded.entry(package).or_default()).insert(module.name.clone());
            }
        }
        let shared = packages.libraries().filter_map(|(package, dir, _)| {
            Some(Shared {
                graph: PACKAGE_GRAPH.to_owned()
                    + &checking.kind_of_check(store, &dir.to_string_lossy()),
                dir: dir.to_path_buf(),
                modules: loaded.remove(package)?,
            })
        });
        Self(shared.collect())
    }

    /// Adds to `graph`, of a project, what others found of the packages it
    /// has not met.
    pub(super) fn adopt(&self, store: &ModuleStore, graph: &mut Graph) {
        for package in &self.0 {
            if !graph.has(|query, key| query == CHECKED && package.owns(query, key))
                && let Some(found) = load(store, &package.graph)
            {
                graph.adopt(found);
            }
        }
    }

    /// Keeps for others what the last run found anew of its packages, beside
    /// what is known of the modules it does not use.
    pub(super) fn tell(&self, store: &ModuleStore, graph: &Graph) {
        let ran = graph.ran();
        for package in &self.0 {
            let found = (ran.iter())
                .filter(|ran| ran.query == CHECKED || ran.query == LOWERED)
                .any(|ran| package.owns(&ran.query, &ran.key));
            if !found {
                continue;
            }
            let mut bytes = graph.save_of(|query, key| package.owns(query, key));
            if let Some(known) = load(store, &package.graph)
                && let Some(mut all) = Graph::restore(&bytes)
            {
                all.adopt(known);
                bytes = all.save();
            }
            (store.save)(&package.graph, &bytes);
        }
    }
}
