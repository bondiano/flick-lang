//! The Go release adapter supplies primitive bindings, the Go boundary cost
//! model, and visibility to the shared type-preserving optimizer passes.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use flick_backend::{BuildRequest, ModuleRole};
use flick_backend_support::Known;
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, instance_summary};
use flick_backend_support::opt;
use flick_ir::Module;

use super::data::Data;

const MAX_GENERIC_CACHE_ENTRIES: usize = 512;

pub(super) struct OptimizeIndex<'a> {
    builtin_set: BTreeSet<&'a str>,
    modules_by_name: BTreeMap<&'a str, &'a Module>,
    exports_by_mod: BTreeMap<&'a str, BTreeSet<&'a str>>,
    arities: BTreeMap<(&'a str, &'a str), usize>,
    generics_cache: RefCell<BTreeMap<(String, String), Option<opt::Generic>>>,
}

impl<'a> OptimizeIndex<'a> {
    pub(super) fn new(request: &'a BuildRequest, data: &'a Data) -> Self {
        let non_builtin: BTreeSet<&str> = request
            .modules
            .iter()
            .filter(|m| m.role != ModuleRole::Builtin)
            .map(|m| m.name.as_str())
            .collect();
        let builtin_set = request
            .modules
            .iter()
            .filter(|m| m.role == ModuleRole::Builtin && !non_builtin.contains(m.name.as_str()))
            .map(|m| m.name.as_str())
            .collect();
        let modules_by_name = data
            .program
            .modules
            .iter()
            .map(|m| (m.name.as_str(), m))
            .collect();
        let exports_by_mod = data
            .facts
            .iter()
            .map(|(k, v)| (k.as_str(), v.exports.iter().map(String::as_str).collect()))
            .collect();
        let mut arities = BTreeMap::new();
        for m in &data.program.modules {
            for (name, arity) in m.items.iter().filter_map(opt::arity) {
                arities.entry((m.name.as_str(), name)).or_insert(arity);
            }
        }
        Self {
            builtin_set,
            modules_by_name,
            exports_by_mod,
            arities,
            generics_cache: RefCell::new(BTreeMap::new()),
        }
    }

    fn lookup_generic(&self, owner: &str, name: &str) -> Option<opt::Generic> {
        let key = (owner.to_owned(), name.to_owned());
        if let Some(cached) = self.generics_cache.borrow().get(&key) {
            return cached.clone();
        }
        let computed = self.modules_by_name.get(owner).and_then(|m| {
            let exports = self.exports_by_mod.get(owner)?;
            opt::names_only(m, name, &|n| exports.contains(n))
        });
        let mut cache = self.generics_cache.borrow_mut();
        if cache.len() < MAX_GENERIC_CACHE_ENTRIES {
            cache.insert(key, computed.clone());
        }
        computed
    }

    /// `name` of `owner` also when it names what its module keeps, for the
    /// evaluator, which runs that code and never copies it.
    fn lookup_definition(&self, owner: &str, name: &str) -> Option<opt::Generic> {
        let module = self.modules_by_name.get(owner)?;
        opt::names_only(module, name, &|_| true)
    }
}

pub(super) fn primitives(
    data: &Data,
    index: &OptimizeIndex<'_>,
    lang: &Known<'_>,
) -> opt::eval::ReviewedPrimitives {
    let builtin = |owner: &str| index.builtin_set.contains(owner);
    opt::eval::ReviewedPrimitives::build(
        &data.program.modules,
        &builtin,
        lang,
        &|module, foreign, prim| data.bindings.allows_primitive(module, foreign, prim),
    )
}

pub(super) fn module(
    request: &BuildRequest,
    index: &OptimizeIndex<'_>,
    module: &Module,
    lang: &Known<'_>,
    primitives: &dyn opt::eval::PrimitiveEval,
    inline_cost: &dyn opt::InlineCost,
) -> (Module, opt::ModuleInlineStats) {
    let mut result = module.clone();
    let mut local_exported: BTreeSet<&str> = index
        .exports_by_mod
        .get(module.name.as_str())
        .cloned()
        .unwrap_or_default();
    local_exported.extend(module.exports.host.iter().map(|h| h.name.as_str()));
    local_exported.extend(
        request
            .exports
            .iter()
            .filter(|e| e.symbol.module == module.name)
            .map(|e| e.symbol.name.as_str()),
    );
    local_exported.extend(
        module
            .initialization
            .prefixes
            .iter()
            .flat_map(|p| p.bindings.iter().map(String::as_str)),
    );
    let exported = |name: &str| local_exported.contains(name);
    let generics = |owner: &str, name: &str| index.lookup_generic(owner, name);
    let definitions = |owner: &str, name: &str| index.lookup_definition(owner, name);
    let arity = |owner: &str, name: &str| index.arities.get(&(owner, name)).copied();
    let builtin = |owner: &str| index.builtin_set.contains(owner);
    let instances = GoInstanceLookup {
        index,
        current_module: &module.name,
    };
    let config = opt::eval::EvalConfig::default();
    let ctx = opt::OptimizeContext {
        exported: &exported,
        generics: &generics,
        definitions: &definitions,
        arity: &arity,
        lang,
        builtin: &builtin,
        eval_config: &config,
        primitives,
        inline_cost,
        instances: &instances,
        spans: &|_| {},
    };
    let report = opt::optimize_with_cost(&mut result, &ctx);
    (result, report.inline)
}

struct GoInstanceLookup<'a> {
    index: &'a OptimizeIndex<'a>,
    current_module: &'a str,
}

impl InstanceLookup for GoInstanceLookup<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        let target = self.index.modules_by_name.get(module)?;
        instance_summary(target, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current_module
            || self
                .index
                .exports_by_mod
                .get(module)
                .is_some_and(|exports| exports.contains(name))
    }
}
