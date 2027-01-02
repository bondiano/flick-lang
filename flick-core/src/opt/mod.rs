//! Compiler adapters for portable optimizer passes; semantic rules live in support.

pub use flick_backend_support::js_fmt::{js_log, js_number, json_string};
pub mod perceus;
#[cfg(not(target_arch = "wasm32"))]
pub mod replay;

#[cfg(not(target_arch = "wasm32"))]
mod portable {
    use crate::codegen::Known;
    use crate::ir::{self, Expr, Module};
    use crate::types;
    use flick_backend_support::dict_norm::{InstanceLookup, NoInstanceLookup};
    use flick_backend_support::opt as portable;
    pub use flick_backend_support::opt::tuple_match;
    pub use flick_backend_support::opt::{
        Arity, BodyKey, BodyStats, CostScope, EvalDecision, EvalDecisionKind, EvalDecisionOutcome,
        EvalTelemetry, FusedLoopKind, FusionDecision, FusionOutcome, FusionReport,
        FusionSkipReason, Generic, InlineBudget, InlineCost, InlineDecision, InlineDecisionOutcome,
        InlinePolicy, InlineTelemetry, InlineWorkBudget, IrShapeCounts, LocalBinding,
        ModuleInlineStats, NoInlineCost, OptimizeContext, OptimizeReport, OptimizeTelemetry,
        OptimizeTelemetryReport, PipelineProducerKind, ResultContext, arity, count_expr_ir_shape,
        count_module_ir_shape, module_ir_nodes, names_only, rename, stop_reason_str,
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
            &[],
            exported,
            generics,
            generics,
            arity,
            primitives,
            &NoInlineCost,
        );
    }

    /// The release optimizer for a user module, whose evaluator runs the
    /// `definitions` of other modules, also those that name what their module
    /// keeps; `own` names the other modules the build compiles from source.
    #[allow(clippy::too_many_arguments)]
    pub fn optimize_with_cost(
        module: &mut Module,
        own: &[&str],
        exported: &dyn Fn(&str) -> bool,
        generics: Generics,
        definitions: Generics,
        arity: Arity,
        primitives: &dyn portable::eval::PrimitiveEval,
        inline_cost: &dyn InlineCost,
    ) -> OptimizeReport {
        optimize_with_cost_and_instances(
            module,
            own,
            exported,
            generics,
            definitions,
            arity,
            primitives,
            inline_cost,
            &NoInstanceLookup,
        )
    }

    /// [`optimize_with_cost`] with an explicit cross-module [`InstanceLookup`]
    /// for quantified dictionary normalization and specialization.
    #[allow(clippy::too_many_arguments)]
    pub fn optimize_with_cost_and_instances(
        module: &mut Module,
        own: &[&str],
        exported: &dyn Fn(&str) -> bool,
        generics: Generics,
        definitions: Generics,
        arity: Arity,
        primitives: &dyn portable::eval::PrimitiveEval,
        inline_cost: &dyn InlineCost,
        instances: &dyn InstanceLookup,
    ) -> OptimizeReport {
        let mut own = own.to_vec();
        let name = module.name.clone();
        own.push(&name);
        optimize_with_cost_mode(
            module,
            exported,
            generics,
            definitions,
            arity,
            primitives,
            inline_cost,
            instances,
            &own,
        )
    }

    /// [`optimize_with_cost`] for a built-in stdlib/core module itself.
    #[allow(clippy::too_many_arguments)]
    pub fn optimize_builtin_with_cost(
        module: &mut Module,
        own: &[&str],
        exported: &dyn Fn(&str) -> bool,
        generics: Generics,
        definitions: Generics,
        arity: Arity,
        primitives: &dyn portable::eval::PrimitiveEval,
        inline_cost: &dyn InlineCost,
    ) -> OptimizeReport {
        optimize_builtin_with_cost_and_instances(
            module,
            own,
            exported,
            generics,
            definitions,
            arity,
            primitives,
            inline_cost,
            &NoInstanceLookup,
        )
    }

    /// [`optimize_builtin_with_cost`] with an explicit cross-module
    /// [`InstanceLookup`].
    #[allow(clippy::too_many_arguments)]
    pub fn optimize_builtin_with_cost_and_instances(
        module: &mut Module,
        own: &[&str],
        exported: &dyn Fn(&str) -> bool,
        generics: Generics,
        definitions: Generics,
        arity: Arity,
        primitives: &dyn portable::eval::PrimitiveEval,
        inline_cost: &dyn InlineCost,
        instances: &dyn InstanceLookup,
    ) -> OptimizeReport {
        optimize_with_cost_mode(
            module,
            exported,
            generics,
            definitions,
            arity,
            primitives,
            inline_cost,
            instances,
            own,
        )
    }

    /// [`optimize_with_cost`] with opt-in deterministic telemetry and custom evaluator budgets.
    #[allow(clippy::too_many_arguments)]
    pub fn optimize_with_telemetry(
        module: &mut Module,
        own: &[&str],
        exported: &dyn Fn(&str) -> bool,
        generics: Generics,
        definitions: Generics,
        arity: Arity,
        eval_config: &portable::eval::EvalConfig,
        primitives: &dyn portable::eval::PrimitiveEval,
        inline_cost: &dyn InlineCost,
    ) -> OptimizeTelemetryReport {
        let mut own = own.to_vec();
        let name = module.name.clone();
        own.push(&name);
        let table = ir::lang_items();
        let known = Known::of_program(&table, &own);
        let builtin = |m: &str| {
            known.builtin(m) && types::builtin_sources().iter().any(|(name, _)| *name == m)
        };
        let ctx = OptimizeContext {
            exported,
            generics,
            definitions,
            arity,
            lang: &known,
            builtin: &builtin,
            eval_config,
            primitives,
            inline_cost,
            instances: &NoInstanceLookup,
            spans: &|_| {},
        };
        portable::optimize_with_telemetry(module, &ctx)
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
        instances: &dyn InstanceLookup,
        own: &[&str],
    ) -> OptimizeReport {
        let table = ir::lang_items();
        let known = Known::of_program(&table, own);
        let builtin = |m: &str| {
            known.builtin(m) && types::builtin_sources().iter().any(|(name, _)| *name == m)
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
            instances,
            spans: &|_| {},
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
        let builtin =
            |m: &str| m != own && types::builtin_sources().iter().any(|(name, _)| *name == m);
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
}

#[cfg(not(target_arch = "wasm32"))]
pub use portable::*;

#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod bounds_tests;
#[cfg(all(test, feature = "native-project", not(target_arch = "wasm32")))]
mod callsite_cost_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod compose_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod eval_definitions_tests;
#[cfg(all(test, feature = "native-project", not(target_arch = "wasm32")))]
mod eval_fn_records_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod eval_generate_tests;
#[cfg(all(test, feature = "native-project", not(target_arch = "wasm32")))]
mod eval_pipelines_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod eval_primitives_tests;
#[cfg(all(test, feature = "native-project", not(target_arch = "wasm32")))]
mod eval_show_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod eval_structural_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod eval_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod fuse_list_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod fuse_pipeline_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod fuse_shared_tests;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod gadt_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod inline_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod known_case_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod lazy_local_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod lazy_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod list_shape_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod projection_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod record_shape_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod replay_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod resort_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod section_generated_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod section_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod shape_tests;
#[cfg(all(test, feature = "native-project", not(target_arch = "wasm32")))]
mod specialization_parity_tests;
#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod tests;

#[cfg(all(test, feature = "native-js", not(target_arch = "wasm32")))]
mod devirt_tests;
