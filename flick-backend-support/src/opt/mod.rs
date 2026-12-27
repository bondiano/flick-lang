//! The release optimizer: typed IR passes that keep every observable
//! contract of the debug lowering. Rules: `docs/src/content/docs/reference/codegen.md`.
//!
//! - [`devirt`]: a default an instance takes as its own method, the code of
//!   methods of known instances, and a `match` of a known constructor;
//! - [`specialize`]: a copy of a function of the module for the numeric
//!   instances it is called with, whose methods become operators;
//! - [`cost`]: unified call-site release inlining (small functions, single-use
//!   private callees, projections, shape-driven combinators, and target
//!   [`InlineCost`] boundary savings) with separate work and size budgets;
//! - [`beta`]: beta reduction and block hoisting out of call positions;
//! - [`project`]: a known projection, a path of field reads, applied or
//!   mapped over a list by `List.map`, is its reads;
//! - [`known`]: a function that chooses what it gives is inlined where that
//!   spares an object, and a `match` goes to where its data is known, so a
//!   value built only to be taken apart is not built;
//! - [`fold`]: literal expressions with exact JS semantics, constant branches;
//! - [`bounds`]: a guard that is the bounds check of a proven read is one
//!   checked read;
//! - [`shape`]: `List.length`, `List.get` and field reads of literals;
//! - alias and constant propagation, and moving a pure value that cannot
//!   throw to its one use;
//! - [`fuse`]: `Seq` and `List` combinators of a `for` run in its loop;
//! - [`lazy`]: lazy cells a program need not make: one nothing reads, one of
//!   a value, made done, and one forced where it is made; a force of a cell an
//!   earlier force left done; a pure, loop-invariant lazy hoisted out of a
//!   loop; and no state for a `let lazy` read once;
//! - [`sroa`]: temporary records and tuples split into their parts;
//! - dead code: unused pure bindings and private top-level values.
//!
//! Code generation adds the rest in release: worker functions for known
//! full applications (`add$2`) and direct methods of canonical instances.
//! Nothing here reassociates arithmetic, folds `x * 0`, runs or memoizes a
//! task, merges layers, moves a service lookup across `provide` or drops a
//! runtime call: only pure code is rewritten, and the lazy cells of [`lazy`],
//! each a contextual equivalence of the core.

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
mod project;
mod resort;
mod shape;
mod simplify;
mod specialize;
mod sroa;
pub mod transient;
pub mod tuple_match;
mod types;
#[cfg(feature = "typed-ir")]
mod variant_sroa;
mod walk;
#[cfg(feature = "typed-ir")]
pub use annotated::optimize_annotated;
pub use bounds::BoundsRewrite;
pub use cost::{
    CostScope, InlineBudget, InlineCost, InlineWorkBudget, LocalBinding, ModuleInlineStats,
    NoInlineCost, OptimizeContext, OptimizeReport, ResultContext, module_ir_nodes,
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
#[cfg(feature = "native-project")]
pub use legacy_bare::{strip_legacy_bare_generic, strip_legacy_bare_types};
pub use transient::{TransientCaps, TransientPlan, TransientStats};
pub use walk::{Arity, arity, rename};

use std::cell::RefCell;
use std::collections::HashMap;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use crate::dict_norm::{InstanceLookup, NoInstanceLookup};
use crate::ir::{Expr, Item, ItemKind, Module};
pub use crate::js_fmt::{js_log, js_number, json_string};
use crate::ownership::{reconcile_module_ownership, scalarize_private_scratch_slots};
pub use simplify::simplify;
use simplify::{atom, place_expr as place, simplify_with};
#[cfg(test)]
use simplify::{flatten, pass, propagate_block as propagate};
pub use specialize::{Generic, names_only};

/// Rounds of inlining: a body inlined in the first may inline again.
const ROUNDS: usize = 2;

/// How many functions in a row are inlined into each other where that
/// spares an object, as a chain of combinators is.
const STEPS: usize = 8;

/// The arity known of a value of another module that is no function.
const NO_ARITY: usize = usize::MAX;

/// The values of the other modules of the build, by module and name: their
/// type and dictionary parameters and body, when the body names only what
/// its module exports.
pub type Generics<'a> = &'a dyn Fn(&str, &str) -> Option<Generic>;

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
    specialize::specialize_with_types(
        module,
        ctx.generics,
        ctx.lang,
        &instances,
        preserve_types,
        ctx.inline_cost.specialize_prim_classes(),
    );
    specialize::pure_effects::specialize_pure_effects(module, ctx.definitions, preserve_types);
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
        telemetry,
        preserve_types,
    };
    for _ in 0..ROUNDS {
        run_round(module, ctx, &instances, &elsewhere, &mut state);
    }
    finalize_module(module, ctx, &elsewhere, state.preserve_types);
    state.inline_stats.ir_nodes_after = module_ir_nodes(module);
    let transient =
        transient::analyze_module_stats(module, ctx.lang, ctx.inline_cost.transient_caps());
    OptimizeReport {
        eval: state.counters,
        inline: state.inline_stats,
        transient,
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

struct RoundState<'t> {
    fresh: usize,
    module_steps: u32,
    retries: eval::RetryTracker,
    counters: eval::EvalCounters,
    inline_stats: ModuleInlineStats,
    inline_work: cost::InlineWorkState,
    telemetry: Option<(&'t mut OptimizeTelemetry, &'t mut u64)>,
    preserve_types: bool,
}

fn run_round(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    instances: &dyn InstanceLookup,
    elsewhere: &dyn Fn(&str, &str) -> Option<usize>,
    st: &mut RoundState<'_>,
) {
    eta::module(module, elsewhere);
    constants::constants(module, ctx.lang, st.preserve_types);
    let lookup = devirt::Lookup::with_instances(module, ctx.generics, ctx.lang, instances);
    let own: HashMap<String, usize> = module
        .items
        .iter()
        .filter_map(walk::arity)
        .map(|(n, a)| (n.to_owned(), a))
        .collect();
    let mod_name = module.name.clone();
    let cost_round = cost::CostRound::new(&mod_name, &module.items, ctx, st.preserve_types);
    let arities = |m: &str, n: &str| {
        if m == mod_name {
            own.get(n).copied()
        } else {
            elsewhere(m, n)
        }
    };
    for item in &mut module.items {
        let (mode, enclosing) = cost::CostRound::mode_of(item);
        let compact = item.optimize_mode() == Some(flick_ir::OptimizeMode::Size);
        for body in bodies(item) {
            devirt::methods(body, &lookup, &mut st.fresh, 0);
            cost_round.run_fast_paths(
                body,
                mode,
                enclosing.as_deref(),
                ctx,
                instances,
                &arities,
                st.preserve_types,
                &mut st.fresh,
                &mut st.inline_stats,
                &mut st.inline_work,
                st.telemetry.as_mut().map(|(t, _)| &mut t.inline),
            );
            // The compact call path measures the simplified replacement.
            // Expanding a mapped projection here would bypass that check.
            if !compact {
                project::projections(
                    body,
                    &|m, n| cost_round.projection_path(m, n),
                    ctx.lang,
                    &mut st.fresh,
                );
            }
            fuse::fuse(body, &mut st.fresh, ctx.lang);
            lazy::hoist(body, &mut st.fresh, ctx.lang);
            simplify_with(body, &arities, ctx.lang, st.preserve_types);
            for _ in 0..STEPS {
                let inlined = cost_round.run_body(
                    body,
                    mode,
                    enclosing.as_deref(),
                    ctx,
                    instances,
                    &arities,
                    st.preserve_types,
                    &mut st.fresh,
                    &mut st.inline_stats,
                    &mut st.inline_work,
                    st.telemetry.as_mut().map(|(t, _)| &mut t.inline),
                );
                if !(inlined
                    | known::branches(body, &mut st.fresh)
                    | devirt::named_scrutinees(body, &mut st.fresh, ctx.lang, st.preserve_types)
                    | shape::shapes(body, &mut st.fresh, ctx.primitives, st.preserve_types))
                {
                    break;
                }
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
            if lazy::hoist(body, &mut st.fresh, ctx.lang) {
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
        }
    }
    run_eval_pass(module, ctx, instances, &cost_round, &arities, st);
    for item in &mut module.items {
        for body in bodies(item) {
            if fuse_list::fuse_with_report(
                body,
                &mut st.fresh,
                ctx.lang,
                fuse_list::FuseMode::All,
                st.telemetry.as_mut().map(|(t, _)| &mut t.fusion),
            ) {
                fuse::fuse_for(body, &mut st.fresh, ctx.lang);
                simplify_with(body, &arities, ctx.lang, st.preserve_types);
            }
        }
    }
}

fn run_eval_pass(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    instances: &dyn InstanceLookup,
    inliner: &cost::CostRound<'_>,
    arities: &dyn Fn(&str, &str) -> Option<usize>,
    st: &mut RoundState<'_>,
) {
    #[cfg(not(target_arch = "wasm32"))]
    let eval_start = st.telemetry.as_ref().map(|_| Instant::now());
    let eval_lookup = devirt::Lookup::with_instances(module, ctx.definitions, ctx.lang, instances);
    let changed = eval::run_module_pass_with_opt(
        module,
        ctx.exported,
        &eval_lookup,
        ctx.definitions,
        ctx.generics,
        inliner,
        arities,
        ctx.lang,
        ctx.primitives,
        ctx.eval_config,
        &mut st.module_steps,
        &mut st.retries,
        &mut st.counters,
        st.telemetry.as_mut().map(|(t, _)| &mut t.eval),
        &mut st.fresh,
        st.preserve_types,
    );
    #[cfg(not(target_arch = "wasm32"))]
    if let (Some(start), Some((_, nanos))) = (eval_start, st.telemetry.as_mut()) {
        let elapsed = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        **nanos = nanos.saturating_add(elapsed);
    }
    if changed {
        for item in &mut module.items {
            for body in bodies(item) {
                simplify_with(body, arities, ctx.lang, st.preserve_types);
            }
        }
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
