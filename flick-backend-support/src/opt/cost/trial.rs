//! Bounded speculative trial execution for target `InlineCost`, known cases of
//! hinted callees and `@inline always` call-site decisions.

use crate::ir::{Expr, ExprKind, Pat};
use flick_ir::{Dict, InlineHint, OptimizeMode, Span, TypeRef};

use super::candidates::Callee;
use super::decision::RawCall;
use super::helpers::{
    can_subst_callable_arg, count_given_uses, dict_is_pure, infer_type_args, subst_local,
};
use super::pass::{PassEnv, WalkMode, WalkState, walk_expr};
use super::{CostScope, InlineWorkState, ModuleInlineStats};
use crate::opt::eval::{InlineDecision, InlineDecisionOutcome, InlinePolicy};
use crate::opt::inline;
use crate::opt::specialize::instantiate_with_instances;
use crate::opt::walk::{respan, size};
use crate::opt::{devirt, known, shape, simplify_with};

pub(super) fn try_inline_trial(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    callee: &Callee,
    scope: &CostScope<'_>,
    known_case: bool,
) -> Option<Expr> {
    let is_always = callee.inline == Some(InlineHint::Always) && callee.flags.is_always();
    let policy = policy_of(st, is_always, known_case)?;
    if policy == InlinePolicy::CostTrial && !st.env.inline_cost.may_save_boundary(e, scope) {
        return None;
    }
    let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
    for (param_name, dict_arg) in callee.dicts.iter().zip(raw.dicts) {
        if !dict_is_pure(dict_arg, count_given_uses(&callee.body, param_name)) {
            if is_always && st.trial_depth == 0 {
                st.record_decision(make_inline_decision(
                    e.span,
                    raw,
                    policy,
                    InlineDecisionOutcome::DeclinedIneligible,
                    before_nodes,
                    None,
                    0,
                ));
            }
            return None;
        }
    }
    let callee_nodes = u32::try_from(callee.body_nodes).unwrap_or(u32::MAX);
    let work_budget = st.env.work_budget;
    if st.trial_depth == 0 {
        if st
            .work
            .retries
            .should_skip(e, before_nodes, work_budget.max_failed_retries)
            || st.work.trials_used >= work_budget.max_trials
            || st.work.work_used.saturating_add(callee_nodes) > work_budget.max_trial_work
        {
            st.stats.calls_declined_work_budget += 1;
            st.record_decision(make_inline_decision(
                e.span,
                raw,
                policy,
                InlineDecisionOutcome::DeclinedWorkBudget,
                before_nodes,
                None,
                0,
            ));
            return None;
        }
        st.work.trials_used = st.work.trials_used.saturating_add(1);
        st.work.work_used = st.work.work_used.saturating_add(callee_nodes);
        st.stats.trials_run = st.stats.trials_run.saturating_add(1);
        st.stats.trial_work_used = st.stats.trial_work_used.saturating_add(callee_nodes);
    }

    let mut trial_fresh = *st.fresh;
    let mut trial = build_trial_expr(e, raw, callee, st.env, &mut trial_fresh);
    st.active.push((raw.module.to_owned(), raw.name.to_owned()));
    simplify_trial(
        &mut trial,
        st.env,
        &mut trial_fresh,
        scope,
        st.trial_depth,
        st.active,
    );
    st.active.pop();

    let after_nodes = u32::try_from(size(&trial)).unwrap_or(u32::MAX);
    if st.trial_depth == 0 {
        st.work.work_used = st.work.work_used.saturating_add(after_nodes);
        st.stats.trial_work_used = st.stats.trial_work_used.saturating_add(after_nodes);
    }

    let savings = if st.env.cost_enabled {
        st.env.inline_cost.boundary_savings(e, &trial, scope)
    } else {
        0
    };
    let growth = after_nodes.saturating_sub(before_nodes);
    let outcome = classify_trial(st, policy, growth, savings);
    if st.trial_depth == 0 {
        record_trial(
            st,
            e,
            raw,
            policy,
            outcome,
            before_nodes,
            after_nodes,
            growth,
            savings,
        );
    }
    if outcome != InlineDecisionOutcome::Accepted {
        return None;
    }
    *st.fresh = trial_fresh;
    Some(trial)
}

/// Why the trial is made: `None` where the caller asks for no optimization.
fn policy_of(st: &WalkState<'_, '_>, is_always: bool, known_case: bool) -> Option<InlinePolicy> {
    if is_always {
        return Some(InlinePolicy::HintAlways);
    }
    match st.optimize {
        Some(OptimizeMode::Speed) => Some(InlinePolicy::OptimizeSpeed),
        Some(OptimizeMode::Size) => Some(InlinePolicy::OptimizeSize),
        Some(OptimizeMode::None) => None,
        None if known_case => Some(InlinePolicy::KnownCase),
        None => Some(InlinePolicy::CostTrial),
    }
}

fn classify_trial(
    st: &WalkState<'_, '_>,
    policy: InlinePolicy,
    growth: u32,
    savings: u32,
) -> InlineDecisionOutcome {
    if policy == InlinePolicy::CostTrial && savings == 0 {
        InlineDecisionOutcome::DeclinedCost
    } else if (policy == InlinePolicy::OptimizeSize && growth > 0)
        || growth > st.env.budget.max_call_growth
        || (st.trial_depth == 0
            && st.stats.inline_node_growth.saturating_add(growth) > st.env.budget.max_module_growth)
    {
        InlineDecisionOutcome::DeclinedSizeBudget
    } else {
        InlineDecisionOutcome::Accepted
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal telemetry recording helper"
)]
fn record_trial(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    policy: InlinePolicy,
    outcome: InlineDecisionOutcome,
    before_nodes: u32,
    after_nodes: u32,
    growth: u32,
    savings: u32,
) {
    match outcome {
        InlineDecisionOutcome::Accepted => {
            st.stats.inline_node_growth += growth;
            if policy == InlinePolicy::HintAlways {
                st.stats.calls_inlined_always += 1;
            } else {
                st.stats.calls_inlined += 1;
            }
            st.stats.boundary_cost_saved += savings;
        }
        InlineDecisionOutcome::DeclinedCost => {
            st.stats.calls_declined_cost += 1;
            st.work.retries.record_failure(e, before_nodes);
        }
        InlineDecisionOutcome::DeclinedSizeBudget | InlineDecisionOutcome::DeclinedWorkBudget => {
            st.stats.calls_declined_budget += 1;
            st.work.retries.record_failure(e, before_nodes);
        }
        InlineDecisionOutcome::DeclinedHintNever
        | InlineDecisionOutcome::DeclinedIneligible
        | InlineDecisionOutcome::DeclinedRecursive => {}
    }
    st.record_decision(make_inline_decision(
        e.span,
        raw,
        policy,
        outcome,
        before_nodes,
        Some(after_nodes),
        savings,
    ));
}

pub(super) fn make_inline_decision(
    span: Span,
    raw: &RawCall<'_>,
    policy: InlinePolicy,
    outcome: InlineDecisionOutcome,
    before_nodes: u32,
    after_nodes: Option<u32>,
    boundary_cost_saved: u32,
) -> InlineDecision {
    InlineDecision {
        span,
        callee: format!("{}.{}", raw.module, raw.name),
        policy,
        outcome,
        before_nodes,
        after_nodes,
        boundary_cost_saved,
    }
}

fn build_trial_expr(
    e: &Expr,
    raw: &RawCall<'_>,
    callee: &Callee,
    env: &PassEnv<'_>,
    fresh: &mut usize,
) -> Expr {
    let mut body = callee.body.clone();
    if raw.module != env.lookup.module {
        respan(&mut body, e.span);
    }
    let inferred: Vec<TypeRef>;
    let type_args: &[TypeRef] =
        if !callee.type_params.is_empty() && raw.type_args.len() != callee.type_params.len() {
            inferred = infer_type_args(callee, &raw.args, e.ty.as_ref());
            &inferred
        } else {
            raw.type_args
        };
    let (params, mut body) = inline::prepare_lambda(
        &callee.type_params,
        callee.params.clone(),
        body,
        type_args,
        e.span,
        fresh,
    );
    if !callee.dicts.is_empty() {
        let given: Vec<(&str, &Dict)> = callee
            .dicts
            .iter()
            .map(String::as_str)
            .zip(raw.dicts)
            .collect();
        instantiate_with_instances(
            &mut body,
            &given,
            env.lang,
            env.instances,
            env.preserve_types,
        );
    }
    let args: Vec<Expr> = raw.args.iter().map(|a| (*a).clone()).collect();
    let last = params.len().saturating_sub(1);
    let mut stmts = Vec::with_capacity(params.len());
    for (i, (p, a)) in params.iter().zip(args).enumerate() {
        if let Pat::Bind(x) = &p.pat
            && can_subst_callable_arg(&body, x, &a)
        {
            subst_local(&mut body, x, &a);
            continue;
        }
        if raw.piped && i == last {
            stmts.insert(0, inline::bind(p, a));
        } else {
            stmts.push(inline::bind(p, a));
        }
    }
    let ty = env
        .preserve_types
        .then(|| e.ty.clone().or_else(|| body.ty.clone()))
        .flatten();
    Expr::with_ty(ExprKind::Block(stmts, body), e.span, ty)
}

fn simplify_trial(
    trial: &mut Expr,
    env: &PassEnv<'_>,
    fresh: &mut usize,
    scope: &CostScope<'_>,
    trial_depth: u8,
    active: &mut Vec<(String, String)>,
) {
    simplify_with(trial, env.arities, env.lang, env.preserve_types);
    let nested_mode = if trial_depth == 0 {
        WalkMode::TrialNested
    } else {
        WalkMode::TrialLeaf
    };
    for _ in 0..2 {
        let mut nested_stats = ModuleInlineStats::default();
        let mut nested_work = InlineWorkState::default();
        let mut nested = WalkState {
            env,
            mode: nested_mode,
            // Measure the whole simplified result against the outer goal.
            optimize: None,
            fresh,
            stats: &mut nested_stats,
            work: &mut nested_work,
            telemetry: None,
            trial_depth: trial_depth + 1,
            active,
        };
        let mut data = Vec::new();
        let mut changed = walk_expr(
            &mut nested,
            trial,
            scope.locals,
            &mut data,
            scope.result_context,
            false,
            false,
        );
        changed |= known::branches(trial, fresh)
            | devirt::named_scrutinees(trial, fresh, env.lang, env.preserve_types)
            | shape::shapes(trial, fresh, env.primitives, env.preserve_types);
        if !changed {
            break;
        }
        simplify_with(trial, env.arities, env.lang, env.preserve_types);
    }
}
