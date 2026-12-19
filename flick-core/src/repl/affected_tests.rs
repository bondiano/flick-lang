//! What the last accepted revision changed, and the test suites that
//! change reaches through the definitions they use, for `:test --affected`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::mem;
use std::path::PathBuf;
use std::sync::Arc;

use flick_ir::{Initialization, Item, ItemKind, Module};

use super::deps::{each_reference, item_names};
use super::{ProjectRevision, Session};
use crate::project::{Compilation, normalize};
use crate::source::{FileId, Span};
use crate::types::official_package_of;

/// A definition by module and name.
type Def = (String, String);

/// What the revision `from.next()` changed from `from`.
pub(super) struct RevisionChange {
    from: ProjectRevision,
    /// The project definitions it changed, added or removed.
    defs: BTreeSet<Def>,
    /// The first module whose types, constructors or foreign code changed.
    untracked: Option<String>,
    /// The test files it changed, added or removed.
    tests: BTreeSet<PathBuf>,
}

/// The suites `:test --affected` runs and why.
#[derive(Debug, PartialEq, Eq)]
pub struct AffectedTests {
    /// The paths of the suites to run, or `None` to run every suite.
    pub suites: Option<Vec<PathBuf>>,
    /// The revisions compared and why each suite runs, or why all do.
    pub explanation: String,
}

impl Session {
    /// Records what the revision being accepted changes. Called before the
    /// session takes the compilation in, while it still has the last one.
    pub(super) fn record_change(&mut self, compilation: &Compilation) {
        let from = self.project_revision;
        self.last_change = from
            .is_loaded()
            .then(|| self.change_from(from, compilation));
    }

    fn change_from(&self, from: ProjectRevision, compilation: &Compilation) -> RevisionChange {
        let mut change = RevisionChange {
            from,
            defs: BTreeSet::new(),
            untracked: None,
            tests: self.changed_test_paths().into_iter().collect(),
        };
        let mut present = BTreeSet::new();
        for compiled in &compilation.modules {
            if compiled.name.starts_with("Repl.") || compiled.test {
                continue;
            }
            present.insert(compiled.name.as_str());
            let old = self.loaded_modules.get(&compiled.name).map(|s| &s.ir);
            if old.is_some_and(|old| Arc::ptr_eq(old, &compiled.ir)) {
                continue;
            }
            let (new_defs, new_rest) = split(&compiled.ir);
            let old = old.map(|ir| split(ir));
            if old.as_ref().is_some_and(|(_, rest)| *rest != new_rest) {
                change
                    .untracked
                    .get_or_insert_with(|| compiled.name.clone());
            }
            let none = BTreeMap::new();
            let old_defs = old.as_ref().map_or(&none, |(defs, _)| defs);
            let names = (old_defs.keys().chain(new_defs.keys()))
                .filter(|name| old_defs.get(*name) != new_defs.get(*name));
            for name in names {
                change.defs.insert((compiled.name.clone(), name.clone()));
            }
        }
        for (module, state) in &self.loaded_modules {
            let project =
                state.package.is_none() && !state.attached && !module.starts_with("Repl.");
            if project && !present.contains(module.as_str()) {
                for name in state.ir.items.iter().flat_map(item_names) {
                    change.defs.insert((module.clone(), name));
                }
            }
        }
        change
    }

    /// The suites of `compilation`, the accepted revision compiled with its
    /// tests, that the change of the revision reaches.
    #[must_use]
    pub fn affected_tests(&self, compilation: &Compilation) -> AffectedTests {
        let revision = self.project_revision;
        let every = |reason: String| AffectedTests {
            suites: None,
            explanation: format!("every suite: {reason}\n"),
        };
        let Some(change) = &self.last_change else {
            return every(if revision == ProjectRevision::INITIAL {
                format!("{revision} is the first accepted revision")
            } else {
                let from = ProjectRevision::new(revision.as_u64().saturating_sub(1));
                format!("nothing recorded what changed from {from} to {revision}")
            });
        };
        if let Some(module) = &change.untracked {
            return every(format!(
                "the types, constructors or foreign code of {module} changed, which the definitions do not show"
            ));
        }
        let graph = Graph::of(compilation);
        let mut seeds = change.defs.clone();
        for module in &compilation.modules {
            if module.test && change.tests.contains(&normalize(&module.path)) {
                let names = module.ir.items.iter().flat_map(item_names);
                seeds.extend(names.map(|name| (module.name.clone(), name)));
            }
        }
        // the revision pins the library modules it loaded; those only the
        // tests import come from disk, with no revision to compare them to
        let unfollowed: BTreeMap<_, _> = (compilation.modules.iter())
            .filter(|m| !self.loaded_modules.contains_key(&m.name))
            .filter_map(|m| Some((m.name.as_str(), m.package.as_deref()?)))
            .filter(|(module, package)| self.editable(package, module))
            .collect();
        let mut suites: Vec<_> = (compilation.modules.iter())
            .filter(|m| m.test && m.interface.exports_value("tests"))
            .filter(|m| compilation.module_available(&m.name))
            .collect();
        suites.sort_by(|a, b| a.name.cmp(&b.name));
        let mut selected = Vec::new();
        let mut reasons = String::new();
        let mut skipped = Vec::new();
        for suite in suites {
            let reached = graph.reach(&(suite.name.clone(), "tests".to_owned()));
            if let Some(foreign) = reached
                .order
                .iter()
                .find(|def| graph.foreign.contains(*def))
            {
                return every(format!(
                    "{} reaches {}, which is foreign: outside Flick",
                    suite.name,
                    graph.label(foreign)
                ));
            }
            if let Some((def, library)) =
                (reached.order.iter()).find_map(|def| Some((def, unfollowed.get(def.0.as_str())?)))
            {
                return every(format!(
                    "{} reaches {} of the library {library}, which only the tests load: no revision pins it",
                    suite.name,
                    graph.label(def)
                ));
            }
            let reason = if change.tests.contains(&normalize(&suite.path)) {
                "its file changed".to_owned()
            } else if let Some(seed) = reached.order.iter().find(|def| seeds.contains(*def)) {
                let path: Vec<String> = reached.path(seed).iter().map(|d| graph.label(d)).collect();
                format!("{} changed ({})", graph.label(seed), path.join(" ← "))
            } else {
                skipped.push(suite.name.as_str());
                continue;
            };
            let _ = writeln!(reasons, "  {}: {reason}", suite.name);
            // as the runner compares it
            selected.push(suite.path.clone());
        }
        let mut explanation = format!("affected by the change from {}:", change.from);
        if selected.is_empty() {
            explanation.push_str(" none");
        }
        explanation.push('\n');
        explanation.push_str(&reasons);
        if !skipped.is_empty() {
            let _ = writeln!(explanation, "not affected: {}", skipped.join(", "));
        }
        AffectedTests {
            suites: Some(selected),
            explanation,
        }
    }
}

impl Session {
    /// Whether the library `package`, which has `module`, may change on
    /// disk: a path dependency, or one the manifest does not pin that is
    /// not official.
    fn editable(&self, package: &str, module: &str) -> bool {
        let dependencies = &self.project.config.dependencies;
        match dependencies.iter().find(|d| d.name == package) {
            Some(dependency) => dependency.path().is_some(),
            None => official_package_of(module).is_none(),
        }
    }
}

/// A module's named definitions, and the rest of it the definitions do not
/// show, both without source positions, which other edits move.
fn split(module: &Module) -> (BTreeMap<String, Item>, Module) {
    let mut rest = module.clone();
    rest.each_span_mut(&mut |span| *span = Span::new(FileId::default(), 0, 0));
    let mut defs = BTreeMap::new();
    for item in mem::take(&mut rest.items) {
        let names = item_names(&item);
        if names.is_empty() {
            rest.items.push(item);
            continue;
        }
        for name in names {
            defs.insert(name, item.clone());
        }
    }
    // these follow the definitions: their names, order and ownership
    rest.labels.clear();
    rest.initialization = Initialization::default();
    rest.exports.values.clear();
    rest.exports.ownership_evidence.clear();
    (defs, rest)
}

/// What each definition of a compilation uses directly.
struct Graph {
    uses: BTreeMap<Def, BTreeSet<Def>>,
    /// The foreign definitions of the project's own modules.
    foreign: BTreeSet<Def>,
    instances: BTreeSet<Def>,
}

/// The definitions a suite reaches, nearest first, each with the one it
/// was reached from.
struct Reached {
    order: Vec<Def>,
    from: BTreeMap<Def, Def>,
}

impl Reached {
    /// The definitions from the start to `def`.
    fn path(&self, def: &Def) -> Vec<Def> {
        let mut path = vec![def.clone()];
        while let Some(previous) = self.from.get(&path[path.len() - 1]) {
            path.push(previous.clone());
        }
        path.reverse();
        path
    }
}

impl Graph {
    fn of(compilation: &Compilation) -> Self {
        let mut graph = Self {
            uses: BTreeMap::new(),
            foreign: BTreeSet::new(),
            instances: BTreeSet::new(),
        };
        for module in &compilation.modules {
            for item in &module.ir.items {
                let mut used = BTreeSet::new();
                each_reference(item, &mut |_, used_module, name| {
                    used.insert((used_module.to_owned(), name.to_owned()));
                });
                for name in item_names(item) {
                    let def = (module.name.clone(), name);
                    match item.kind {
                        ItemKind::Instance { .. } => {
                            graph.instances.insert(def.clone());
                        }
                        ItemKind::Foreign(_) if module.package.is_none() => {
                            graph.foreign.insert(def.clone());
                        }
                        _ => {}
                    }
                    graph.uses.insert(def, used.clone());
                }
            }
        }
        graph
    }

    /// Breadth first, so each path is a shortest one.
    fn reach(&self, start: &Def) -> Reached {
        let mut reached = Reached {
            order: vec![start.clone()],
            from: BTreeMap::new(),
        };
        let mut queue = VecDeque::from([start.clone()]);
        while let Some(def) = queue.pop_front() {
            for used in self.uses.get(&def).into_iter().flatten() {
                if used != start && !reached.from.contains_key(used) {
                    reached.from.insert(used.clone(), def.clone());
                    reached.order.push(used.clone());
                    queue.push_back(used.clone());
                }
            }
        }
        reached
    }

    /// `App.Calc.price`, or `instance Show Money (App.Calc)`.
    fn label(&self, (module, name): &Def) -> String {
        if self.instances.contains(&(module.clone(), name.clone())) {
            format!("instance {name} ({module})")
        } else {
            format!("{module}.{name}")
        }
    }
}
