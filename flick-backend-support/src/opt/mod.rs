//! Release optimizer over typed IR preserving debug-lowering contracts
//! (`docs/src/content/docs/reference/codegen.md`).
//!
//! Passes: [`devirt`], [`specialize`], [`cost`] (unified call-site inlining),
//! [`beta`], [`project`], [`known`], [`fold`], [`bounds`], [`shape`], alias/const
//! propagation, [`fuse`], [`lazy`], [`sroa`], and dead-code elimination.
//! Only pure code and [`lazy`] cells are rewritten — no arithmetic reassociation,
//! task memoization, layer merging, or effect reordering.

#[cfg(feature = "typed-ir")]
mod annotated;
mod beta;
mod bounds;
mod constants;
pub mod cost;
mod dead;
pub mod devirt;
mod eta;
pub mod eval;
mod fold;
mod fuse;
pub mod fuse_list;
mod inline;
mod known;
mod lazy;
#[cfg(feature = "native-project")]
mod legacy_bare;
mod modules;
mod project;
mod resort;
mod round;
mod shape;
mod simplify;
mod spans;
mod specialize;
mod sroa;
pub mod transient;
pub mod tuple_match;
mod types;
#[cfg(feature = "typed-ir")]
mod variant_sroa;
mod walk;
mod worklist;
#[cfg(feature = "typed-ir")]
pub use annotated::optimize_annotated;
pub use bounds::BoundsRewrite;
pub use cost::{
    CostScope, DEFAULT_MIN_HOT_CALLS, InlineBudget, InlineCost, InlineWorkBudget, LocalBinding,
    ModuleInlineStats, NoInlineCost, OptimizeContext, OptimizeReport, ProfileInlineCost,
    ResultContext, module_ir_nodes,
};
pub use eval::{
    BodyKey, BodyStats, EvalDecision, EvalDecisionKind, EvalDecisionOutcome, EvalTelemetry,
    InlineDecision, InlineDecisionOutcome, InlinePolicy, InlineTelemetry, IrShapeCounts,
    OptimizeTelemetry, OptimizeTelemetryReport, count_expr_ir_shape, count_module_ir_shape,
    stop_reason_str,
};
pub use fuse_list::{
    FusedLoopKind, FusionDecision, FusionOutcome, FusionReport, FusionSkipReason,
    PipelineProducerKind,
};
pub use inline::{exits, is_sensitive_foreign};
#[cfg(feature = "native-project")]
pub use legacy_bare::{strip_legacy_bare_generic, strip_legacy_bare_types};
pub use modules::{Body, Given, Modules};
use round::{RoundState, run_round};
pub use transient::{TransientCaps, TransientPlan, TransientStats};
pub use walk::{Arity, arity, droppable, each_use, rename, size};
pub use worklist::WorklistStats;

use std::cell::RefCell;
use std::collections::HashMap;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use crate::dict_norm::NoInstanceLookup;
use crate::ir::{Expr, Item, ItemKind, Module};
pub use crate::js_fmt::{js_log, js_number, json_string};
use crate::ownership::{reconcile_module_ownership, scalarize_private_scratch_slots};
pub use simplify::simplify;
use simplify::{atom, place_expr as place, simplify_with};
#[cfg(test)]
use simplify::{flatten, pass, propagate_block as propagate};
pub use spans::{Phase, Spans};
pub use specialize::{Generic, names_only};

/// Rounds of inlining: a body inlined in the first may inline again.
const ROUNDS: usize = 2;

/// Library functions a rewrite can call although the program does not, besides
/// the lang items. What leaves unused functions out before the rewrites keeps them.
pub const CALLED_BY_REWRITES: [(&str, &str); 4] = [
    ("List.Core", "reverse"),
    ("OwnedArray.Core", "raw_as_slice"),
    ("OwnedArray.Core", "raw_slice_get"),
    ("OwnedArray.Core", "raw_slice_length"),
];

/// How many functions in a row are inlined into each other where that
/// spares an object, as a chain of combinators is.
const STEPS: usize = 8;

/// The arity known of a value of another module that is no function.
const NO_ARITY: usize = usize::MAX;

/// The values of the other modules of the build, by module and name: their
/// type and dictionary parameters and body, when the body names only what
/// its module exports.
pub type Generics<'a> = &'a dyn Bodies;

/// The functions, values, methods and superclass dictionaries of the modules
/// of a build, as [`names_only`] names them.
pub trait Bodies {
    fn body(&self, module: &str, name: &str) -> Option<Generic>;

    /// The same where its code may be left out: for what the rest of it
    /// decides alone. Who keeps the answers of a build learns from it that a
    /// module does not depend on the code.
    fn head(&self, module: &str, name: &str) -> Option<Generic> {
        self.body(module, name)
    }
}

impl<F: Fn(&str, &str) -> Option<Generic>> Bodies for F {
    fn body(&self, module: &str, name: &str) -> Option<Generic> {
        self(module, name)
    }
}

/// Optimizes `module` in place; `exported` tells the values importers see,
/// `generics` what [`specialize`] may copy, [`inline`] may inline and the
/// evaluator may run from other modules, `arity` how many arguments a
/// function of another module takes before its body runs.
pub fn optimize(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
) {
    let config = eval::EvalConfig::default();
    let _ = optimize_with_eval(
        module,
        exported,
        generics,
        arity,
        lang,
        builtin,
        &config,
        &eval::NoPrimitives,
    );
}

/// [`optimize_with_eval`] in legacy bare-constructor mode (for backends that
/// have not migrated to full IR 0.14 layout types yet).
#[cfg(feature = "native-project")]
#[allow(
    clippy::too_many_arguments,
    reason = "explicit optimizer configuration boundary"
)]
pub fn optimize_legacy_bare(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
    eval_config: &eval::EvalConfig,
    primitives: &dyn eval::PrimitiveEval,
) -> eval::EvalCounters {
    let ctx = OptimizeContext {
        exported,
        generics,
        definitions: generics,
        arity,
        lang,
        builtin,
        eval_config,
        primitives,
        inline_cost: &NoInlineCost,
        instances: &NoInstanceLookup,
        spans: &|_| {},
    };
    optimize_inner(module, &ctx, false, None).eval
}

/// [`optimize`], with explicit evaluator budgets and a target [`eval::PrimitiveEval`]
/// hook, returning stable internal outcome counters.
#[allow(
    clippy::too_many_arguments,
    reason = "explicit optimizer configuration boundary"
)]
pub fn optimize_with_eval(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    generics: Generics,
    arity: Arity,
    lang: &crate::Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
    eval_config: &eval::EvalConfig,
    primitives: &dyn eval::PrimitiveEval,
) -> eval::EvalCounters {
    let ctx = OptimizeContext {
        exported,
        generics,
        definitions: generics,
        arity,
        lang,
        builtin,
        eval_config,
        primitives,
        inline_cost: &NoInlineCost,
        instances: &NoInstanceLookup,
        spans: &|_| {},
    };
    optimize_inner(module, &ctx, true, None).eval
}

/// Optimizes `module` in place with both [`eval::PrimitiveEval`] and a target
/// [`InlineCost`] model, returning evaluator and per-module inlining statistics;
/// the evaluator runs the `definitions` of other modules, not only `generics`.
pub fn optimize_with_cost(module: &mut Module, ctx: &OptimizeContext<'_>) -> OptimizeReport {
    optimize_inner(module, ctx, true, None)
}

/// [`optimize_with_cost`] with opt-in deterministic evaluator and inlining
/// telemetry plus wall-clock timings (#809, #869).
pub fn optimize_with_telemetry(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
) -> OptimizeTelemetryReport {
    let shape_before = count_module_ir_shape(module);
    let mut telemetry = OptimizeTelemetry {
        shape_before,
        ..OptimizeTelemetry::default()
    };
    let mut eval_wall_nanos = 0u64;
    #[cfg(not(target_arch = "wasm32"))]
    let total_start = Instant::now();
    let report = optimize_inner(
        module,
        ctx,
        true,
        Some((&mut telemetry, &mut eval_wall_nanos)),
    );
    #[cfg(not(target_arch = "wasm32"))]
    let total_wall_nanos = u64::try_from(total_start.elapsed().as_nanos()).unwrap_or(u64::MAX);
    #[cfg(target_arch = "wasm32")]
    let total_wall_nanos = 0u64;
    telemetry.shape_after = count_module_ir_shape(module);
    OptimizeTelemetryReport {
        report,
        telemetry,
        eval_wall_nanos,
        total_wall_nanos,
    }
}

fn optimize_inner(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    preserve_types: bool,
    mut telemetry: Option<(&mut OptimizeTelemetry, &mut u64)>,
) -> OptimizeReport {
    let prepare = ctx.span(Phase::Prepare);
    let ir_nodes_before = module_ir_nodes(module);
    tuple_match::fold_tuple_matches(module);
    let preserve_types = cfg!(feature = "typed-ir") && preserve_types;
    let mut fresh = 0;
    let found: RefCell<HashMap<String, usize>> = RefCell::default();
    let elsewhere = |m: &str, name: &str| {
        let key = format!("{m}.{name}");
        let known = found.borrow().get(&key).copied();
        let taken = known.unwrap_or_else(|| {
            let taken = (ctx.arity)(m, name).unwrap_or(NO_ARITY);
            found.borrow_mut().insert(key, taken);
            taken
        });
        (taken != NO_ARITY).then_some(taken)
    };
    let instances = specialize::normalize::CombinedInstanceLookup::new(module, ctx.instances);
    specialize::normalize::normalize_module_dicts(module, &instances);
    devirt::defaults(
        module,
        &devirt::Lookup::with_instances(module, ctx.generics, ctx.lang, &instances),
        &mut fresh,
    );
    let name = module.name.clone();
    for item in &mut module.items {
        for body in bodies(item) {
            resort::drop_repeated(body, ctx.lang);
            let rewrites = telemetry.as_mut().map(|(t, _)| (&*name, &mut t.bounds));
            bounds::fuse_guards(body, &mut fresh, ctx.lang, rewrites);
            let mut pre_report = telemetry.as_ref().map(|_| FusionReport::default());
            fuse_list::fuse_with_report(
                body,
                &mut fresh,
                ctx.lang,
                fuse_list::FuseMode::DeferKnownLists,
                pre_report.as_mut(),
            );
            if let (Some(rep), Some((t, _))) = (pre_report, telemetry.as_mut()) {
                t.fusion.merge_fused(rep);
            }
        }
    }
    drop(prepare);
    let specialize = ctx.span(Phase::Specialize);
    specialize::specialize_with_types(
        module,
        ctx.generics,
        ctx.lang,
        &instances,
        preserve_types,
        ctx.inline_cost.specialize_prim_classes(),
    );
    specialize::pure_effects::specialize_pure_effects(module, ctx.definitions, preserve_types);
    drop(specialize);
    let budget = ctx.inline_cost.budget();
    let mut state = RoundState {
        fresh,
        module_steps: ctx.eval_config.max_module_steps,
        retries: eval::RetryTracker::default(),
        counters: eval::EvalCounters::default(),
        inline_stats: ModuleInlineStats {
            ir_nodes_before,
            max_module_growth: budget.max_module_growth,
            ..ModuleInlineStats::default()
        },
        inline_work: cost::InlineWorkState::default(),
        worklist: WorklistStats::default(),
        telemetry,
        preserve_types,
    };
    let mut dirty_seed: Option<Vec<bool>> = None;
    for _ in 0..ROUNDS {
        let changed = run_round(
            module,
            ctx,
            &instances,
            &elsewhere,
            dirty_seed.as_deref(),
            &mut state,
        );
        dirty_seed = Some(changed);
    }
    let unsettled = dirty_seed.is_some_and(|changed| changed.contains(&true));
    state.worklist.modules_unsettled = usize::from(unsettled);
    state.counters.steps = (ctx.eval_config.max_module_steps - state.module_steps).into();
    let _span = ctx.span(Phase::Finalize);
    finalize_module(module, ctx, &elsewhere, state.preserve_types);
    state.inline_stats.ir_nodes_after = module_ir_nodes(module);
    let transient =
        transient::analyze_module_stats(module, ctx.lang, ctx.inline_cost.transient_caps());
    OptimizeReport {
        eval: state.counters,
        inline: state.inline_stats,
        transient,
        worklist: state.worklist,
    }
}

fn finalize_module(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    elsewhere: &dyn Fn(&str, &str) -> Option<usize>,
    preserve_types: bool,
) {
    #[cfg(feature = "typed-ir")]
    let own: HashMap<String, usize> = module
        .items
        .iter()
        .filter_map(walk::arity)
        .map(|(n, a)| (n.to_owned(), a))
        .collect();
    #[cfg(feature = "typed-ir")]
    let mod_name = module.name.clone();
    #[cfg(feature = "typed-ir")]
    let arities = |m: &str, n: &str| {
        if m == mod_name {
            own.get(n).copied()
        } else {
            elsewhere(m, n)
        }
    };
    #[cfg(not(feature = "typed-ir"))]
    let _ = (elsewhere, preserve_types);
    for item in &mut module.items {
        for body in bodies(item) {
            #[cfg(feature = "typed-ir")]
            for _ in 0..4 {
                if !variant_sroa::split_expr(body, ctx.lang, preserve_types) {
                    break;
                }
                simplify_with(body, &arities, ctx.lang, preserve_types);
            }
            lazy::localize(body, ctx.lang);
        }
    }
    let _ = scalarize_private_scratch_slots(module);
    specialize::pure_effects::strip_pure_at_once(module);
    dead::unused_items(module, ctx.exported);
    #[cfg(feature = "typed-ir")]
    variant_sroa::hoist_constants(module, preserve_types);
    if !module.exports.ownership_evidence.is_empty()
        || module.exports.values.iter().any(|v| v.ownership.is_some())
    {
        reconcile_module_ownership(module);
    }
}

/// Only optional rewrite passes use this view. In particular, keep walking
/// every reference in a skipped body when computing reachability.
fn bodies(item: &mut Item) -> Vec<&mut Expr> {
    if !item.allows_optimization() {
        return Vec::new();
    }
    match &mut item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => vec![body],
        ItemKind::Instance { methods, .. } => methods.iter_mut().map(|(_, m)| m).collect(),
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

// Here, since a line above would move the places that the components name.
mod limits;

#[cfg(test)]
mod context_tests;
#[cfg(test)]
mod depth_tests;
#[cfg(test)]
mod flatten_tests;
#[cfg(all(test, feature = "typed-ir"))]
mod quantified_tests;
#[cfg(all(test, feature = "typed-ir"))]
mod specialize_hint_tests;
#[cfg(all(test, feature = "typed-ir"))]
mod specialize_tests;
#[cfg(all(test, feature = "typed-ir"))]
mod variant_sroa_tests;
#[cfg(test)]
mod worklist_tests;
