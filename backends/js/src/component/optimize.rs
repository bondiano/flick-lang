//! Release passes operate on explicit IR, visibility and lang-item facts.

use super::data::Data;
use crate::codegen::{self, Known, Worker};
use crate::effects::runtime_specifier;
use flick_backend::{BuildRequest, ModuleRole, Profile};
use flick_backend_support::dict_norm::ModuleSliceLookup;
use flick_backend_support::opt;
use flick_ir::Module;
use std::collections::{HashMap, HashSet};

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
    let builtin = |owner: &str| {
        !request
            .modules
            .iter()
            .any(|m| m.name == owner && m.role != ModuleRole::Builtin)
            && request
                .modules
                .iter()
                .any(|m| m.name == owner && m.role == ModuleRole::Builtin)
    };
    opt::eval::ReviewedPrimitives::for_js(
        &data.program.modules,
        &builtin,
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
    let mut result = module.clone();
    let exported = |name: &str| {
        data.facts[&module.name].exports.iter().any(|e| e == name)
            || extra_exports
                .is_some_and(|refs| refs.iter().any(|(m, n)| m == &module.name && n == name))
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
    let generics = |owner: &str, name: &str| {
        let module = data.program.modules.iter().find(|m| m.name == owner)?;
        let facts = data.facts.get(owner)?;
        opt::names_only(module, name, &|name| {
            facts.exports.iter().any(|e| e == name)
        })
    };
    let definitions = |owner: &str, name: &str| {
        let module = data.program.modules.iter().find(|m| m.name == owner)?;
        opt::names_only(module, name, &|_| true)
    };
    let arity = |owner: &str, name: &str| {
        let module = data.program.modules.iter().find(|m| m.name == owner)?;
        module
            .items
            .iter()
            .filter_map(opt::arity)
            .find_map(|(n, arity)| (n == name).then_some(arity))
    };
    let builtin = |owner: &str| {
        !request
            .modules
            .iter()
            .any(|m| m.name == owner && m.role != ModuleRole::Builtin)
            && request
                .modules
                .iter()
                .any(|m| m.name == owner && m.role == ModuleRole::Builtin)
    };
    let instances = ModuleSliceLookup::new(&data.program.modules, &module.name, |owner, name| {
        data.facts
            .get(owner)
            .is_some_and(|f| f.exports.iter().any(|e| e == name))
    });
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
        instances: &instances,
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
