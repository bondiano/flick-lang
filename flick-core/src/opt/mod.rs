//! Compiler adapters for portable optimizer passes; semantic rules live in support.

pub mod perceus;

use crate::codegen::Known;
use crate::ir::{self, Expr, Module};
use crate::types;
use flick_backend_support::opt as portable;
pub use flick_backend_support::opt::tuple_match;
pub use flick_backend_support::opt::{
    Arity, CostScope, Generic, InlineBudget, InlineCost, LocalBinding, ModuleInlineStats,
    NoInlineCost, OptimizeContext, OptimizeReport, ResultContext, arity, js_log, js_number,
    json_string, module_ir_nodes, names_only, rename,
};
#[cfg(feature = "native-project")]
pub use flick_backend_support::opt::{strip_legacy_bare_generic, strip_legacy_bare_types};

pub use portable::Generics;

pub fn optimize(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
) {
    optimize_with_primitives(
        module,
        exported,
        generics,
        arity,
        &portable::eval::NoPrimitives,
    );
}

pub fn optimize_with_primitives(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    primitives: &dyn portable::eval::PrimitiveEval,
) {
    let _ = optimize_with_cost(
        module,
        exported,
        generics,
        generics,
        arity,
        primitives,
        &NoInlineCost,
    );
}

/// The release optimizer for a user module, whose evaluator runs the
/// `definitions` of other modules, also those that name what their module keeps.
pub fn optimize_with_cost(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    definitions: Generics,
    arity: Arity,
    primitives: &dyn portable::eval::PrimitiveEval,
    inline_cost: &dyn InlineCost,
) -> OptimizeReport {
    let own = module.name.clone();
    optimize_with_cost_mode(
        module,
        exported,
        generics,
        definitions,
        arity,
        primitives,
        inline_cost,
        Some(&own),
    )
}

/// [`optimize_with_cost`] for a built-in stdlib/core module itself.
pub fn optimize_builtin_with_cost(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    definitions: Generics,
    arity: Arity,
    primitives: &dyn portable::eval::PrimitiveEval,
    inline_cost: &dyn InlineCost,
) -> OptimizeReport {
    optimize_with_cost_mode(
        module,
        exported,
        generics,
        definitions,
        arity,
        primitives,
        inline_cost,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn optimize_with_cost_mode(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    definitions: Generics,
    arity: Arity,
    primitives: &dyn portable::eval::PrimitiveEval,
    inline_cost: &dyn InlineCost,
    exclude_own_from_builtin: Option<&str>,
) -> OptimizeReport {
    let table = ir::lang_items();
    let known = Known::of(&table);
    let builtin = |m: &str| {
        exclude_own_from_builtin != Some(m)
            && types::builtin_sources().iter().any(|(name, _)| *name == m)
    };
    let config = portable::eval::EvalConfig::default();
    let ctx = OptimizeContext {
        exported,
        generics,
        definitions,
        arity,
        lang: &known,
        builtin: &builtin,
        eval_config: &config,
        primitives,
        inline_cost,
    };
    portable::optimize_with_cost(module, &ctx)
}

#[cfg(feature = "native-project")]
pub fn optimize_legacy_bare(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    primitives: &dyn portable::eval::PrimitiveEval,
) {
    let table = ir::lang_items();
    let known = Known::of(&table);
    let own = module.name.clone();
    let builtin = |m: &str| m != own && types::builtin_sources().iter().any(|(name, _)| *name == m);
    let config = portable::eval::EvalConfig::default();
    let _ = portable::optimize_legacy_bare(
        module, exported, generics, arity, &known, &builtin, &config, primitives,
    );
}

pub fn simplify(expr: &mut Expr) {
    let table = ir::lang_items();
    let known = Known::of(&table);
    portable::simplify(expr, &known);
}

#[cfg(all(test, feature = "native-js"))]
mod compose_tests;
#[cfg(all(test, feature = "native-js"))]
mod eval_definitions_tests;
#[cfg(all(test, feature = "native-js"))]
mod eval_generate_tests;
#[cfg(all(test, feature = "native-js"))]
mod eval_primitives_tests;
#[cfg(all(test, feature = "native-js"))]
mod eval_structural_tests;
#[cfg(all(test, feature = "native-js"))]
mod eval_tests;
#[cfg(test)]
mod gadt_tests;
#[cfg(all(test, feature = "native-js"))]
mod inline_tests;
#[cfg(all(test, feature = "native-js"))]
mod lazy_local_tests;
#[cfg(all(test, feature = "native-js"))]
mod lazy_tests;
#[cfg(all(test, feature = "native-js"))]
mod list_shape_tests;
#[cfg(all(test, feature = "native-js"))]
mod projection_tests;
#[cfg(all(test, feature = "native-js"))]
mod record_shape_tests;
#[cfg(all(test, feature = "native-js"))]
mod section_generated_tests;
#[cfg(all(test, feature = "native-js"))]
mod section_tests;
#[cfg(all(test, feature = "native-js"))]
mod shape_tests;
#[cfg(all(test, feature = "native-js"))]
mod tests;

#[cfg(all(test, feature = "native-js"))]
mod devirt_tests;
