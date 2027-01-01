//! The items of built-in modules a build can use. A program reaches most
//! built-in modules through a few names each, while the component decodes
//! the whole program at every call; an application emits no other item, so
//! its request leaves them out.

use std::collections::{HashMap, HashSet};

use flick_backend::{BuildRequest, Symbol};
use flick_backend_support::opt::CALLED_BY_REWRITES;
use flick_backend_support::reach::{self, Key};
use flick_core::project::Compiled;
use flick_ir::{Item, ItemKind, Module, ModuleRef, default_method};

use super::Prepared;
use super::program::PreparedProgram;
use crate::backends::options::{OFFICIAL_JS, OFFICIAL_NATIVE};
use crate::commands::build::BuildPlan;
use crate::static_areas::{self, LIBRARY, StaticAreas};

impl Prepared {
    /// Leaves the items of built-in modules no root reaches out of the
    /// program. The storage the program demands is settled before, on whole
    /// modules. `--emit-ir` shows what the backend gets, and its build is
    /// never `cacheable`, so it keeps whole modules.
    pub(in crate::backends) fn keep_reached_items(&mut self, output: &BuildPlan) {
        if output.cacheable && emits_only_reached(&self.request, output) {
            self.drop_unreached_items();
        }
    }

    /// The static areas each entry reaches, or the exports of a library: a
    /// program that is linked holds no other one. JavaScript loads whole modules, with the areas nothing uses,
    /// so its entries have all of them.
    pub(in crate::backends) fn static_areas(&self, compiled: &[Compiled]) -> StaticAreas {
        let loads = self.request.backend.identity.id.as_str() == OFFICIAL_JS;
        let declared: Vec<_> = static_areas::declared(compiled).collect();
        let (modules, index) = if declared.is_empty() || loads {
            (Vec::new(), HashMap::new())
        } else {
            let modules: Vec<_> = (self.program.modules())
                .map(|(module, _)| module.read())
                .collect();
            let index = reach::index(&modules);
            (modules, index)
        };
        let key = |symbol: &Symbol| (symbol.module.clone(), symbol.name.clone());
        let entries = (self.request.entries.iter())
            .map(|entry| (entry.name.as_str(), vec![key(&entry.symbol)]));
        let exports = &self.request.exports;
        let library = (self.request.entries.is_empty() && !exports.is_empty())
            .then(|| (LIBRARY, exports.iter().map(|it| key(&it.symbol)).collect()));
        let programs = entries.chain(library).map(|(name, roots): (_, Vec<Key>)| {
            let kept = reach::reachable(&modules, &index, &roots).0;
            let areas = (declared.iter())
                .filter(|(name, _)| loads || index.get(name).is_some_and(|at| kept.contains(at)))
                .map(|((module, name), bytes)| (format!("{module}.{name}"), *bytes));
            (name.to_owned(), areas.collect())
        });
        programs.collect()
    }

    pub(super) fn drop_unreached_items(&mut self) {
        let kept = reached_items(&self.program, &self.request);
        self.program.keep_builtin_items(&kept);
    }
}

/// Whether the backend emits only the items a program reaches, and the same
/// without the others: the Go backend numbers some names by the place of
/// their item, and a library and `--declarations` hold whole built-in modules.
fn emits_only_reached(request: &BuildRequest, output: &BuildPlan) -> bool {
    matches!(
        request.backend.identity.id.as_str(),
        OFFICIAL_JS | OFFICIAL_NATIVE
    ) && output.options.get("kind") != Some("library")
        && !output.extras.dts
        && !output.options.flag("declarations")
}

/// The items of built-in modules to keep, by module and item index: those of
/// entry runners and of modules with an initialization order, every
/// constructor and service, the lang items and the other functions the
/// optimizer can call by itself, exports and root handlers, and what any of
/// them or the project's modules name.
fn reached_items(program: &PreparedProgram, request: &BuildRequest) -> HashSet<(usize, usize)> {
    // all of the project's modules stays, so only the others are looked into
    let builtins: Vec<(usize, &Module)> = (program.modules().enumerate())
        .filter(|(_, (_, builtin))| *builtin)
        .map(|(m, (module, _))| (m, module.read()))
        .collect();
    let modules: Vec<&Module> = builtins.iter().map(|(_, module)| *module).collect();
    let index = reach::index(&modules);
    let runners: HashSet<&str> = (request.entries.iter())
        .filter_map(|entry| entry.runner.as_deref())
        .collect();
    let mut roots: Vec<Key> = (program.lang.iter())
        .map(|item| (item.module.clone(), item.name.clone()))
        .collect();
    roots.extend(CALLED_BY_REWRITES.map(|(module, name)| (module.to_owned(), name.to_owned())));
    let exports = request.exports.iter().map(|export| &export.symbol);
    let handlers = request.root_handlers.iter().map(|root| &root.handler);
    roots.extend(
        (exports.chain(handlers)).map(|symbol| (symbol.module.clone(), symbol.name.clone())),
    );
    let own = program.modules().filter(|(_, builtin)| !builtin);
    for (module, _) in own {
        let reexports = module.exports().reexports.iter();
        roots.extend(reexports.map(|r| (r.module.clone(), r.name.clone())));
        uses_of(module, &mut roots);
    }
    let names: HashSet<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    roots.retain(|(module, _)| names.contains(module.as_str()));
    let mut kept = HashSet::new();
    for (at, module) in modules.iter().enumerate() {
        let whole = !module.initialization.is_empty() || runners.contains(module.name.as_str());
        if whole {
            let reexports = module.exports.reexports.iter();
            roots.extend(reexports.map(|r| (r.module.clone(), r.name.clone())));
        }
        for (i, item) in module.items.iter().enumerate() {
            let named_apart = matches!(
                item.kind,
                ItemKind::Constructor(_) | ItemKind::Service { .. }
            );
            if whole || named_apart {
                kept.insert((at, i));
                reach::uses(item, &mut roots);
            }
        }
    }
    kept.extend(reach::reachable(&modules, &index, &roots).0);
    (kept.into_iter())
        .map(|(at, i)| (builtins[at].0, i))
        .collect()
}

/// The top-level names all of `module` refers to.
pub(super) fn uses_of(module: ModuleRef<'_>, out: &mut Vec<Key>) {
    let Some(facts) = module.facts() else {
        let items = module.read().items.iter();
        return items.for_each(|item| reach::uses(item, out));
    };
    out.extend(facts.globals.iter().cloned());
    let defaults = facts.defaults.iter();
    out.extend(
        defaults.map(|(module, class, method)| (module.clone(), default_method(class, method))),
    );
}

/// `module` with the items `keep` has by index. An export stays by name,
/// without its ownership when its value goes: a claim needs a body.
pub(super) fn with_items(module: &Module, keep: impl Fn(usize) -> bool) -> Module {
    let items: Vec<Item> = (module.items.iter().enumerate())
        .filter(|(i, _)| keep(*i))
        .map(|(_, item)| item.clone())
        .collect();
    let defined: HashSet<String> = items.iter().flat_map(reach::defined).collect();
    let mut exports = module.exports.clone();
    for value in &mut exports.values {
        if !defined.contains(&value.name) {
            value.ownership = None;
        }
    }
    (exports.ownership_evidence).retain(|claim| defined.contains(&claim.item));
    (exports.no_alloc).retain(|demand| defined.contains(&demand.item));
    Module {
        name: module.name.clone(),
        items,
        types: module.types.clone(),
        preambles: module.preambles.clone(),
        labels: module.labels.clone(),
        initialization: module.initialization.clone(),
        records: module.records.clone(),
        package: module.package.clone(),
        exports,
        builtin: module.builtin,
    }
}
