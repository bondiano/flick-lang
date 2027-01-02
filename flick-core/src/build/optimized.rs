//! Modules as a release build optimizes them, with what each takes from the
//! other modules of the build and the built-in ones.

use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, instance_summary};
use flick_backend_support::opt::eval::{PrimitiveEval, ReviewedPrimitives};

use super::builtin_module_of;
use crate::codegen::{EffectBridge, Known};
use crate::project::Compiled;
use crate::{ir, opt, types};

/// The function `name` of `module`, a module of the build or a built-in one,
/// with its dictionary parameters and body: for the optimizer to copy, or,
/// `kept`, also one that names what its module keeps, for the evaluator to run.
fn generic_of(
    modules: &[Compiled],
    module: &str,
    name: &str,
    by_class: bool,
    kept: bool,
) -> Option<opt::Generic> {
    if let Some(m) = modules.iter().find(|m| m.name == module) {
        return opt::names_only(&m.ir, name, &|n| {
            kept || m.interface.exports_runtime_value(n)
        });
    }
    let ir = &builtin_module_of(module, by_class)?.module;
    let interface = types::builtins_of(by_class)
        .iter()
        .find(|i| i.module == module)?;
    opt::names_only(ir, name, &|n| kept || interface.exports_runtime_value(n))
}

/// How many arguments `name` of `module` takes before its body runs, for
/// the optimizer: a module of the build, else a built-in one.
fn arity_of(modules: &[Compiled], module: &str, name: &str, by_class: bool) -> Option<usize> {
    let items = match modules.iter().find(|m| m.name == module) {
        Some(m) => &m.ir.items,
        None => &builtin_module_of(module, by_class)?.module.items,
    };
    (items.iter().filter_map(opt::arity)).find_map(|(n, arity)| (n == name).then_some(arity))
}

/// The IR of `module` of the build `modules` as a release build optimizes
/// it, for every target alike; `by_class` is the mode the build is checked in.
pub fn optimized(modules: &[Compiled], module: &Compiled, by_class: bool) -> ir::Module {
    optimizer(modules, by_class)(module)
}

/// [`optimized`] for many modules of one build: what they share is found once.
pub fn optimizer(
    modules: &[Compiled],
    by_class: bool,
) -> impl Fn(&Compiled) -> ir::Module + Sync + '_ {
    let optimized = optimizer_noting(modules, by_class);
    move |module| optimized(module, &|_, _| ())
}

/// What is called with the module and the name of each definition of another
/// module that is looked at.
pub(crate) type Noted<'a> = dyn Fn(&str, &str) + 'a;

/// [`optimizer`], which notes what a module takes from the others.
pub(crate) fn optimizer_noting(
    modules: &[Compiled],
    by_class: bool,
) -> impl Fn(&Compiled, &Noted<'_>) -> ir::Module + Sync + '_ {
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let table = ir::lang_items();
    let mut names: Vec<&str> = vec!["Int", "String", "List", "List.Core"];
    let known = Known::of_program(&table, &own);
    names.extend(
        [flick_ir::Lang::Instances, flick_ir::Lang::Option]
            .into_iter()
            .filter_map(|role| known.get(role).map(|(module, _)| module)),
    );
    names.sort_unstable();
    names.dedup();
    let reviewed: Vec<ir::Module> = names
        .into_iter()
        .filter_map(|name| builtin_module_of(name, by_class).map(|b| b.module.clone()))
        .collect();
    move |module, noted| {
        let primitives = ReviewedPrimitives::for_js(
            &reviewed,
            &|owner| !own.contains(&owner),
            &Known::of_program(&table, &own),
            by_class,
            EffectBridge::Absent,
            &|_, _| None,
        );
        let cost = &opt::NoInlineCost;
        optimized_noting(modules, module, by_class, &primitives, cost, noted).0
    }
}

#[cfg(feature = "native-js")]
pub(crate) fn optimized_builtin_with_primitives(
    modules: &[Compiled],
    module: &ir::Module,
    by_class: bool,
    exported_value: &dyn Fn(&str) -> bool,
    primitives: &dyn PrimitiveEval,
) -> ir::Module {
    let mut ir = module.clone();
    let exported = |name: &str| {
        let is_host = module.exports.host.iter().any(|h| h.name == name);
        exported_value(name)
            || is_host
            || module
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let generics = |m: &str, name: &str| generic_of(modules, m, name, by_class, false);
    let definitions = |m: &str, name: &str| generic_of(modules, m, name, by_class, true);
    let arity = |m: &str, name: &str| arity_of(modules, m, name, by_class);
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let instances = CompiledInstanceLookup {
        modules,
        current_module: &module.name,
        by_class,
        noted: &|_, _| (),
    };
    let _ = opt::optimize_builtin_with_cost_and_instances(
        &mut ir,
        &own,
        &exported,
        &generics,
        &definitions,
        &arity,
        primitives,
        &opt::NoInlineCost,
        &instances,
    );
    ir
}

#[cfg(feature = "native-js")]
pub(crate) fn optimized_with_primitives(
    modules: &[Compiled],
    module: &Compiled,
    by_class: bool,
    primitives: &dyn PrimitiveEval,
) -> ir::Module {
    optimized_with_cost(modules, module, by_class, primitives, &opt::NoInlineCost).0
}

#[cfg(feature = "native-js")]
pub(crate) fn optimized_with_cost(
    modules: &[Compiled],
    module: &Compiled,
    by_class: bool,
    primitives: &dyn PrimitiveEval,
    inline_cost: &dyn opt::InlineCost,
) -> (ir::Module, opt::ModuleInlineStats) {
    let noted = &|_: &str, _: &str| ();
    optimized_noting(modules, module, by_class, primitives, inline_cost, noted)
}

fn optimized_noting(
    modules: &[Compiled],
    module: &Compiled,
    by_class: bool,
    primitives: &dyn PrimitiveEval,
    inline_cost: &dyn opt::InlineCost,
    noted: &Noted<'_>,
) -> (ir::Module, opt::ModuleInlineStats) {
    let mut ir = (*module.ir).clone();
    let exported = |name: &str| {
        let is_host = module.ir.exports.host.iter().any(|h| h.name == name);
        module.interface.exports_runtime_value(name)
            || is_host
            || module
                .ir
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let generics = |m: &str, name: &str| {
        noted(m, name);
        generic_of(modules, m, name, by_class, false)
    };
    let definitions = |m: &str, name: &str| {
        noted(m, name);
        generic_of(modules, m, name, by_class, true)
    };
    let arity = |m: &str, name: &str| {
        noted(m, name);
        arity_of(modules, m, name, by_class)
    };
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let instances = CompiledInstanceLookup {
        modules,
        current_module: &module.name,
        by_class,
        noted,
    };
    let report = opt::optimize_with_cost_and_instances(
        &mut ir,
        &own,
        &exported,
        &generics,
        &definitions,
        &arity,
        primitives,
        inline_cost,
        &instances,
    );
    (ir, report.inline)
}

struct CompiledInstanceLookup<'a> {
    modules: &'a [Compiled],
    current_module: &'a str,
    by_class: bool,
    noted: &'a Noted<'a>,
}

impl InstanceLookup for CompiledInstanceLookup<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        (self.noted)(module, name);
        if let Some(found) = self.modules.iter().find(|m| m.name == module) {
            return instance_summary(&found.ir, name);
        }
        let builtin = &builtin_module_of(module, self.by_class)?.module;
        instance_summary(builtin, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        if module == self.current_module {
            return true;
        }
        (self.noted)(module, name);
        if let Some(found) = self.modules.iter().find(|m| m.name == module) {
            return found.interface.exports_runtime_value(name);
        }
        builtin_module_of(module, self.by_class)
            .is_some_and(|b| b.module.exports.values.iter().any(|v| v.name == name))
    }
}
