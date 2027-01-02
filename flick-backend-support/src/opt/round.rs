//! Single worklist-driven optimization round coordinating inlining,
//! simplification, bounded concrete evaluation, and list fusion (#2554).

use std::collections::HashMap;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use crate::dict_norm::InstanceLookup;
use crate::ir::{Expr, Module};

use super::cost::{self, ModuleInlineStats, OptimizeContext};
use super::eval::{self, EvalCounters, OptimizeTelemetry};
use super::simplify::simplify_with;
use super::worklist::{BodyEligibility, WorklistStats, expand_dirty_consumers};
use super::{
    Phase, STEPS, bodies, constants, devirt, eta, fuse, fuse_list, known, lazy, project, shape,
    walk,
};

pub(super) struct RoundState<'t> {
    pub(super) fresh: usize,
    pub(super) module_steps: u32,
    pub(super) retries: eval::RetryTracker,
    pub(super) counters: EvalCounters,
    pub(super) inline_stats: ModuleInlineStats,
    pub(super) inline_work: cost::InlineWorkState,
    pub(super) worklist: WorklistStats,
    pub(super) telemetry: Option<(&'t mut OptimizeTelemetry, &'t mut u64)>,
    pub(super) preserve_types: bool,
}

#[expect(
    clippy::too_many_lines,
    reason = "single worklist-driven round coordinating inlining, simplification, eval, and fusion"
)]
pub(super) fn run_round(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    instances: &dyn InstanceLookup,
    elsewhere: &dyn Fn(&str, &str) -> Option<usize>,
    dirty_seed: Option<&[bool]>,
    st: &mut RoundState<'_>,
) -> Vec<bool> {
    let scanned = ctx.span(Phase::Scan);
    let n = module.items.len();
    let mut changed = vec![false; n];
    for idx in eta::module_changed(module, elsewhere) {
        changed[idx] = true;
    }
    for idx in constants::constants(module, ctx.lang, st.preserve_types) {
        changed[idx] = true;
    }
    let active: Option<Vec<bool>> = dirty_seed.map(|prev| {
        let seed: Vec<bool> = (0..n)
            .map(|i| prev.get(i).copied().unwrap_or(true) || changed[i])
            .collect();
        expand_dirty_consumers(module, &seed)
    });
    if let Some(mask) = &active
        && mask.iter().all(|&hit| !hit)
    {
        st.worklist.round_items_skipped += n;
        return changed;
    }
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
    let order = cost::item_visitation_order(&mod_name, &module.items, ctx.inline_cost);
    drop(scanned);
    let preserve_types = st.preserve_types;
    let scan = |body: &Expr| {
        let _span = ctx.span(Phase::Scan);
        BodyEligibility::scan(body, ctx.lang)
    };
    let simplify = |body: &mut Expr| {
        let _span = ctx.span(Phase::Simplify);
        simplify_with(body, &arities, ctx.lang, preserve_types)
    };
    for idx in order {
        if active.as_ref().is_some_and(|mask| !mask[idx]) {
            st.worklist.round_items_skipped += 1;
            continue;
        }
        st.worklist.round_items_visited += 1;
        let item = &mut module.items[idx];
        let (mode, enclosing) = cost::CostRound::mode_of(item);
        let compact = item.optimize_mode() == Some(flick_ir::OptimizeMode::Size);
        let mut item_changed = false;
        for body in bodies(item) {
            let mut elig = scan(body);
            let mut step_changed = false;
            if elig.has_method_or_dicts {
                let _span = ctx.span(Phase::Rewrite);
                step_changed |= devirt::methods(body, &lookup, &mut st.fresh, 0);
            }
            if elig.has_app || step_changed {
                let _span = ctx.span(Phase::Inline);
                step_changed |= cost_round.run_fast_paths(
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
            }
            if step_changed {
                elig = scan(body);
            }
            let rewrite = ctx.span(Phase::Rewrite);
            // The compact call path measures the simplified replacement.
            // Expanding a mapped projection here would bypass that check.
            if !compact && elig.has_app {
                step_changed |= project::projections(
                    body,
                    &|m, n| cost_round.projection_path(m, n),
                    ctx.lang,
                    &mut st.fresh,
                );
            }
            if elig.has_generate || step_changed {
                step_changed |= fuse::fuse(body, &mut st.fresh, ctx.lang);
            }
            if elig.has_lazy || step_changed {
                step_changed |= lazy::hoist(body, &mut st.fresh, ctx.lang);
            }
            drop(rewrite);
            step_changed |= simplify(body);
            if step_changed {
                item_changed = true;
                elig = scan(body);
            }
            let mut settled = false;
            for _ in 0..STEPS {
                let inline = ctx.span(Phase::Inline);
                let inlined = elig.has_app
                    && cost_round.run_body(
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
                drop(inline);
                let rewrite = ctx.span(Phase::Rewrite);
                let branched = elig.has_match && known::branches(body, &mut st.fresh);
                let named = elig.has_match
                    && devirt::named_scrutinees(body, &mut st.fresh, ctx.lang, st.preserve_types);
                let shaped = elig.has_shape
                    && shape::shapes(body, &mut st.fresh, ctx.primitives, st.preserve_types);
                drop(rewrite);
                if !(inlined | branched | named | shaped) {
                    settled = true;
                    break;
                }
                item_changed = true;
                let _ = simplify(body);
                elig = scan(body);
            }
            st.worklist.bodies_out_of_steps += usize::from(!settled);
            let rewrite = ctx.span(Phase::Rewrite);
            let hoisted = elig.has_lazy && lazy::hoist(body, &mut st.fresh, ctx.lang);
            drop(rewrite);
            if hoisted {
                item_changed = true;
                let _ = simplify(body);
            }
        }
        changed[idx] |= item_changed;
    }
    let evaluate = ctx.span(Phase::Evaluate);
    let eval_active: Option<Vec<bool>> = active.as_ref().map(|prev| {
        let seed: Vec<bool> = (0..n).map(|i| prev[i] || changed[i]).collect();
        expand_dirty_consumers(module, &seed)
    });
    let eval_changed = run_eval_pass(
        module,
        ctx,
        instances,
        &cost_round,
        &arities,
        eval_active.as_deref(),
        st,
    );
    for idx in eval_changed {
        changed[idx] = true;
    }
    drop(evaluate);
    let want_fusion_report = st.telemetry.is_some();
    let _span = ctx.span(Phase::Fuse);
    for (idx, item) in module.items.iter_mut().enumerate() {
        if active
            .as_ref()
            .is_some_and(|mask| !mask[idx] && !changed[idx])
        {
            continue;
        }
        for body in bodies(item) {
            if !want_fusion_report && !scan(body).has_collection {
                continue;
            }
            if fuse_list::fuse_with_report(
                body,
                &mut st.fresh,
                ctx.lang,
                fuse_list::FuseMode::All,
                st.telemetry.as_mut().map(|(t, _)| &mut t.fusion),
            ) {
                changed[idx] = true;
                fuse::fuse_for(body, &mut st.fresh, ctx.lang);
                let _ = simplify(body);
            }
        }
    }
    changed
}

fn run_eval_pass(
    module: &mut Module,
    ctx: &OptimizeContext<'_>,
    instances: &dyn InstanceLookup,
    inliner: &cost::CostRound<'_>,
    arities: &dyn Fn(&str, &str) -> Option<usize>,
    active_items: Option<&[bool]>,
    st: &mut RoundState<'_>,
) -> Vec<usize> {
    #[cfg(not(target_arch = "wasm32"))]
    let eval_start = st.telemetry.as_ref().map(|_| Instant::now());
    let eval_lookup = devirt::Lookup::with_instances(module, ctx.definitions, ctx.lang, instances);
    let changed_items = eval::run_module_pass_with_opt(
        module,
        ctx.exported,
        &eval_lookup,
        ctx.definitions,
        ctx.generics,
        instances,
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
        active_items,
    );
    #[cfg(not(target_arch = "wasm32"))]
    if let (Some(start), Some((_, nanos))) = (eval_start, st.telemetry.as_mut()) {
        let elapsed = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        **nanos = nanos.saturating_add(elapsed);
    }
    for &idx in &changed_items {
        st.worklist.eval_items_resimplified += 1;
        for body in bodies(&mut module.items[idx]) {
            let _span = ctx.span(Phase::Simplify);
            let _ = simplify_with(body, arities, ctx.lang, st.preserve_types);
        }
    }
    changed_items
}
