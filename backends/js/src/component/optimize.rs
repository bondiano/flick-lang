//! Release passes operate on explicit IR, visibility and lang-item facts.

use super::data::Data;
use crate::codegen::{self, Known, Worker};
use crate::effects::runtime_specifier;
use flick_backend::{BuildRequest, ModuleRole, Profile};
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, instance_summary};
use flick_backend_support::opt;
use flick_ir::Module;
use std::collections::{HashMap, HashSet};

/// What the optimizer asks of the modules of the program.
pub(super) trait Modules: InstanceLookup {
    /// The body of `name` of `owner` for the evaluator, which runs it, or
    /// only one that may be `copied` elsewhere.
    fn body(&self, owner: &str, name: &str, copied: bool) -> Option<opt::Generic>;
    /// The same without the code.
    fn head(&self, owner: &str, name: &str, copied: bool) -> Option<opt::Generic> {
        self.body(owner, name, copied)
    }
    fn arity(&self, owner: &str, name: &str) -> Option<usize>;
    fn builtin(&self, owner: &str) -> bool;
}

/// The bodies `modules` has, all or those that may be `copied`.
struct Given<'a> {
    modules: &'a dyn Modules,
    copied: bool,
}

impl opt::Bodies for Given<'_> {
    fn body(&self, module: &str, name: &str) -> Option<opt::Generic> {
        self.modules.body(module, name, self.copied)
    }

    fn head(&self, module: &str, name: &str) -> Option<opt::Generic> {
        self.modules.head(module, name, self.copied)
    }
}

/// The whole program, for the optimization of `current`.
struct Whole<'a> {
    request: &'a BuildRequest,
    data: &'a Data,
    current: &'a str,
}

impl Whole<'_> {
    fn module(&self, owner: &str) -> Option<&Module> {
        self.data.program.modules.iter().find(|m| m.name == owner)
    }
}

impl InstanceLookup for Whole<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        instance_summary(self.module(module)?, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current
            || (self.data.facts.get(module)).is_some_and(|f| f.exports.iter().any(|e| e == name))
    }
}

impl Modules for Whole<'_> {
    fn body(&self, owner: &str, name: &str, copied: bool) -> Option<opt::Generic> {
        let module = self.module(owner)?;
        if !copied {
            return opt::names_only(module, name, &|_| true);
        }
        let facts = self.data.facts.get(owner)?;
        opt::names_only(module, name, &|name| {
            facts.exports.iter().any(|e| e == name)
        })
    }

    fn arity(&self, owner: &str, name: &str) -> Option<usize> {
        (self.module(owner)?.items.iter())
            .filter_map(opt::arity)
            .find_map(|(n, arity)| (n == name).then_some(arity))
    }

    fn builtin(&self, owner: &str) -> bool {
        builtin(self.request, owner)
    }
}

pub(super) fn builtin(request: &BuildRequest, owner: &str) -> bool {
    let mut roles = (request.modules.iter())
        .filter(|m| m.name == owner)
        .map(|m| m.role)
        .peekable();
    roles.peek().is_some() && roles.all(|role| role == ModuleRole::Builtin)
}

pub(super) type Exports = (
    HashMap<(String, String), Worker>,
    HashSet<(String, String, String)>,
);

pub(super) fn exports(request: &BuildRequest, data: &Data) -> Exports {
    let mut exports = Exports::default();
    if request.target.profile != Profile::Release {
        return exports;
    }
    let layouts = codegen::program_layouts(&data.program.modules.iter().collect::<Vec<_>>());
    for module in &data.program.modules {
        let layout = |name: &str| (layouts.get(&(module.name.clone(), name.to_owned()))).copied();
        let facts = &data.facts[&module.name];
        let foreign_spec = |spec: &str| {
            data.foreign
                .iter()
                .find(|r| r.module == module.name && r.spec == spec)
                .map_or_else(|| runtime_specifier(data.rt, spec), |r| r.specifier.clone())
        };
        for (name, worker) in module.items.iter().filter_map(|item| {
            codegen::exported_worker_for(item, &layout, data.rt, data.bridge, &foreign_spec)
        }) {
            if facts.exports.iter().any(|e| e == name)
                || module.exports.host.iter().any(|h| h.name == name)
                || request
                    .exports
                    .iter()
                    .any(|e| e.symbol.module == module.name && e.symbol.name == name)
            {
                exports.0.insert((module.name.clone(), name.into()), worker);
            }
        }
        for (instance, method) in module.items.iter().flat_map(codegen::direct_methods) {
            exports
                .1
                .insert((module.name.clone(), instance.into(), method.into()));
        }
    }
    exports
}

pub(super) fn primitives(
    request: &BuildRequest,
    data: &Data,
    lang: &Known<'_>,
) -> opt::eval::ReviewedPrimitives {
    opt::eval::ReviewedPrimitives::for_js(
        &data.program.modules,
        &|owner| builtin(request, owner),
        lang,
        data.rt,
        data.bridge,
        &|module, spec| {
            data.foreign
                .iter()
                .find(|r| r.module == module && r.spec == spec)
                .map(|r| r.specifier.as_str())
        },
    )
}

pub(super) fn module(
    request: &BuildRequest,
    data: &Data,
    module: &Module,
    lang: &Known<'_>,
    primitives: &dyn opt::eval::PrimitiveEval,
    extra_exports: Option<&HashSet<(String, String)>>,
) -> Module {
    let modules = Whole {
        request,
        data,
        current: &module.name,
    };
    let named = |name: &str| {
        extra_exports.is_some_and(|refs| refs.iter().any(|(m, n)| m == &module.name && n == name))
    };
    module_among(request, data, module, lang, primitives, &named, &modules)
}

/// `module`, of which others use the names `named` says besides those it
/// exports, optimized among `modules`.
pub(super) fn module_among(
    request: &BuildRequest,
    data: &Data,
    module: &Module,
    lang: &Known<'_>,
    primitives: &dyn opt::eval::PrimitiveEval,
    named: &dyn Fn(&str) -> bool,
    modules: &dyn Modules,
) -> Module {
    let mut result = module.clone();
    let exported = |name: &str| {
        data.facts[&module.name].exports.iter().any(|e| e == name)
            || named(name)
            || module.exports.host.iter().any(|h| h.name == name)
            || request
                .exports
                .iter()
                .any(|e| e.symbol.module == module.name && e.symbol.name == name)
            || module
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let given = |copied| Given { modules, copied };
    let (generics, definitions) = (given(true), given(false));
    let arity = |owner: &str, name: &str| modules.arity(owner, name);
    let builtin = |owner: &str| modules.builtin(owner);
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
        inline_cost: &opt::NoInlineCost,
        instances: modules,
        spans: &|phase| match phase {
            Some(phase) => data.spans.enter(phase as u32),
            None => data.spans.leave(),
        },
    };
    let report = opt::optimize_with_cost(&mut result, &ctx);
    for (counter, (_, amount)) in (0..).zip(report.counters()) {
        data.spans.count(counter, amount);
    }
    result
}
