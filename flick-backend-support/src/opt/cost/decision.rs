//! Unified call-site decision engine: fast paths, shape-driven benefit proofs,
//! and bounded speculative target boundary-cost trials.

use std::collections::HashMap;

use crate::ir::{Expr, ExprKind, Pat, Stage, Stmt};
use flick_ir::{Dict, TypeRef};

use super::candidates::{Callee, CalleeOrigin};
use super::helpers::{
    can_subst_callable_arg, count_given_uses, dict_is_pure, infer_type_args, subst_local,
};
use super::pass::{PassEnv, WalkMode, WalkState, walk_expr};
use super::shape_signal::{
    SubstKind, evaluate_shape_benefit, substitute_once, substitute_record_fields,
};
use super::{CostScope, InlineWorkState, ModuleInlineStats};
use crate::opt::eval::{InlineDecision, InlineDecisionOutcome, InlinePolicy};
use crate::opt::inline;
use crate::opt::specialize::instantiate_with_instances;
use crate::opt::walk::{respan, size};
use crate::opt::{devirt, known, shape, simplify_with};

/// Maximum forwarding-wrapper unwind depth for small built-in fast paths
/// (`Option.as_void` -> `Option.as_` -> `Option.map`).
const MAX_BUILTIN_UNWIND_DEPTH: u8 = 3;

pub(super) struct RawCall<'a> {
    pub module: &'a str,
    pub name: &'a str,
    pub type_args: &'a [TypeRef],
    pub dicts: &'a [Dict],
    pub args: Vec<&'a Expr>,
    pub piped: bool,
}

/// Parses a pure-stage full/partial application spine `f a b` or `b |> f a`
/// targeting a top-level global (optionally carrying explicit class `Dicts`).
pub(super) fn parse_raw_call(e: &Expr) -> Option<RawCall<'_>> {
    let (mut head, mut piped) = (e, None);
    if let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: true,
    } = &e.kind
    {
        (head, piped) = (func, Some(&**arg));
    }
    let (head, mut args) = head.pure_spine();
    let (module, name, type_args, dicts): (&str, &str, &[TypeRef], &[Dict]) = match &head.kind {
        ExprKind::Global {
            module,
            name,
            type_args,
        } => (module, name, type_args, &[]),
        ExprKind::Dicts(inner, dicts) => match &inner.kind {
            ExprKind::Global {
                module,
                name,
                type_args,
            } => (module, name, type_args, dicts),
            _ => return None,
        },
        _ => return None,
    };
    args.extend(piped);
    (!args.is_empty()).then_some(RawCall {
        module,
        name,
        type_args,
        dicts,
        args,
        piped: piped.is_some(),
    })
}

/// Evaluates and applies the single release inlining decision for call site `e`.
///
/// Priority order:
/// 1. Cheap fast paths (`Projection`, `Small`, `SingleUsePrivate`) — zero
///    speculative trial work.
/// 2. Target-neutral shape benefits (single-use callable / callback-record
///    arguments, known-data scrutinees, taken-apart results, small built-in
///    forwarding wrappers).
/// 3. Target boundary-cost speculative trial (`InlineCost`), gated by strictly
///    separate work/retry (`InlineWorkBudget`) and code-size (`InlineBudget`)
///    limits.
pub(super) fn decide_call_site(
    st: &mut WalkState<'_, '_>,
    e: &mut Expr,
    scope: &CostScope<'_>,
    data: &[String],
    taken_apart: bool,
    unwind_depth: u8,
) -> bool {
    let Some(raw) = parse_raw_call(e) else {
        return false;
    };
    if st
        .active
        .iter()
        .any(|(m, n)| m == raw.module && n == raw.name)
    {
        return false;
    }
    let Some(callee) = st.env.lookup.get(raw.module, raw.name) else {
        return false;
    };
    if raw.args.len() != callee.params.len() || raw.dicts.len() != callee.dicts.len() {
        return false;
    }

    let is_own = callee.origin == CalleeOrigin::SameModule;
    let foreign_only_fast = matches!(
        st.mode,
        WalkMode::ForeignOnly | WalkMode::TrialNested | WalkMode::TrialLeaf
    );

    // Tier 1: Cheap fast paths (zero speculative trial work, zero dict args).
    if callee.dicts.is_empty() && st.mode != WalkMode::TrialLeaf && (!foreign_only_fast || !is_own)
    {
        let allow_once = st.mode == WalkMode::FastOnly && st.trial_depth == 0;
        if let Some(reason) = classify_fast_path(&callee, raw.name, allow_once, st.env) {
            let is_builtin_external = callee.origin == CalleeOrigin::Builtin;
            let replacement = build_fast_replacement(st, e, &raw, &callee, reason);
            *e = replacement;
            // Unwind short chains of small built-in forwarding wrappers (`Option.as_void`
            // -> `Option.as_` -> `Option.map`) in the same pass so shape-driven and
            // scalarization decisions see the underlying combinator immediately.
            if is_builtin_external && unwind_depth < MAX_BUILTIN_UNWIND_DEPTH {
                let unwind_mode = match st.mode {
                    WalkMode::ForeignOnly | WalkMode::TrialNested => WalkMode::ForeignOnly,
                    _ => WalkMode::FastOnly,
                };
                unwind_fast(st, e, unwind_mode, unwind_depth + 1);
            }
            return true;
        }
    }
    if st.mode == WalkMode::FastOnly {
        return false;
    }

    // Tier 2: Target-neutral shape-driven decisions (closure, branch, allocation wins).
    if callee.dicts.is_empty()
        && (!foreign_only_fast || !is_own)
        && let Some(subst) = evaluate_shape_benefit(
            &callee,
            &raw.args,
            data,
            taken_apart,
            st.env.lookup.own_is_builtin,
        )
    {
        let replacement = build_shaped_replacement(st, e, &raw, &callee, subst);
        *e = replacement;
        return true;
    }

    // Tier 3: Target boundary-cost speculative trial (InlineCost hook).
    if !st.env.cost_enabled
        || !callee.flags.is_cost_eligible()
        || !matches!(st.mode, WalkMode::Full | WalkMode::TrialNested)
    {
        return false;
    }
    let Some(replacement) = try_cost_trial(st, e, &raw, &callee, scope) else {
        return false;
    };
    *e = replacement;
    true
}

#[derive(Clone, Copy)]
enum FastReason {
    Projection,
    Small,
    SingleUsePrivate,
}

fn classify_fast_path(
    callee: &Callee,
    name: &str,
    allow_once: bool,
    env: &PassEnv<'_>,
) -> Option<FastReason> {
    if callee.flags.is_projection() {
        return Some(FastReason::Projection);
    }
    if callee.flags.is_small() {
        return Some(FastReason::Small);
    }
    if allow_once
        && callee.flags.is_single_use_private()
        && !env.consumed_once.borrow().contains(name)
    {
        return Some(FastReason::SingleUsePrivate);
    }
    None
}

fn build_fast_replacement(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    callee: &Callee,
    reason: FastReason,
) -> Expr {
    let theirs = callee.origin != CalleeOrigin::SameModule;
    if matches!(reason, FastReason::SingleUsePrivate) {
        st.env
            .consumed_once
            .borrow_mut()
            .insert(raw.name.to_owned());
    }
    let type_args = raw.type_args.to_vec();
    let args: Vec<Expr> = raw.args.iter().map(|a| (*a).clone()).collect();
    let piped = raw.piped;
    let mut body = callee.body.clone();
    if theirs {
        respan(&mut body, e.span);
    }
    let (params, body) = inline::prepare_lambda(
        &callee.type_params,
        callee.params.clone(),
        body,
        &type_args,
        e.span,
        st.fresh,
    );
    let mut stmts: Vec<Stmt> = params
        .iter()
        .zip(args)
        .map(|(p, a)| inline::bind(p, a))
        .collect();
    if piped {
        stmts.rotate_right(1);
    }
    let ty = st
        .env
        .preserve_types
        .then(|| e.ty.clone().or_else(|| body.ty.clone()))
        .flatten();
    let out = Expr::with_ty(ExprKind::Block(stmts, body), e.span, ty);
    if st.trial_depth == 0 && !matches!(st.mode, WalkMode::ForeignOnly) {
        let policy = match reason {
            FastReason::Projection => {
                st.stats.calls_inlined_projection += 1;
                InlinePolicy::Projection
            }
            FastReason::Small => {
                st.stats.calls_inlined_small += 1;
                InlinePolicy::Small
            }
            FastReason::SingleUsePrivate => {
                st.stats.calls_inlined_once += 1;
                InlinePolicy::SingleUsePrivate
            }
        };
        if st.telemetry.is_some() {
            let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
            let after_nodes = Some(u32::try_from(size(&out)).unwrap_or(u32::MAX));
            st.record_decision(make_inline_decision(
                e.span,
                raw,
                policy,
                InlineDecisionOutcome::Accepted,
                before_nodes,
                after_nodes,
                0,
            ));
        }
    }
    out
}

fn unwind_fast(st: &mut WalkState<'_, '_>, e: &mut Expr, mode: WalkMode, unwind_depth: u8) {
    let saved_mode = st.mode;
    st.mode = mode;
    e.walk_postorder_mut(&mut |node| {
        if matches!(
            node.kind,
            ExprKind::App {
                stage: Stage::Pure,
                ..
            }
        ) {
            let scope = CostScope {
                module: st.env.lookup.module,
                result_context: super::ResultContext::Natural,
                locals: &[],
            };
            let _ = decide_call_site(st, node, &scope, &[], false, unwind_depth);
        }
    });
    st.mode = saved_mode;
}

fn build_shaped_replacement(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    callee: &Callee,
    subst: Vec<SubstKind>,
) -> Expr {
    let theirs = callee.origin != CalleeOrigin::SameModule;
    let type_args: Vec<TypeRef> = raw.type_args.to_vec();
    let args: Vec<Expr> = raw.args.iter().map(|a| (*a).clone()).collect();
    let piped = raw.piped;
    let mut body = callee.body.clone();
    if theirs {
        respan(&mut body, e.span);
    }
    let (params, mut body) = inline::prepare_lambda(
        &callee.type_params,
        callee.params.clone(),
        body,
        &type_args,
        e.span,
        st.fresh,
    );
    let last = params.len().saturating_sub(1);
    let mut stmts = Vec::new();
    for (i, ((p, a), kind)) in params.iter().zip(args).zip(subst).enumerate() {
        match (&p.pat, kind) {
            (Pat::Bind(x), SubstKind::Callable) => substitute_once(&mut body, x, &mut Some(a)),
            (Pat::Bind(x), SubstKind::CallbackRecord) => {
                if let ExprKind::Record(fields) = a.into_kind() {
                    let mut map: HashMap<String, Expr> = fields.into_iter().collect();
                    substitute_record_fields(&mut body, x, &mut map);
                }
            }
            _ if piped && i == last => stmts.insert(0, inline::bind(p, a)),
            _ => stmts.push(inline::bind(p, a)),
        }
    }
    let ty = st
        .env
        .preserve_types
        .then(|| e.ty.clone().or_else(|| body.ty.clone()))
        .flatten();
    let out = Expr::with_ty(ExprKind::Block(stmts, body), e.span, ty);
    if st.trial_depth == 0 && !matches!(st.mode, WalkMode::ForeignOnly) {
        st.stats.calls_inlined_shaped += 1;
        if st.telemetry.is_some() {
            let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
            let after_nodes = Some(u32::try_from(size(&out)).unwrap_or(u32::MAX));
            st.record_decision(make_inline_decision(
                e.span,
                raw,
                InlinePolicy::Shaped,
                InlineDecisionOutcome::Accepted,
                before_nodes,
                after_nodes,
                0,
            ));
        }
    }
    out
}

fn try_cost_trial(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    callee: &Callee,
    scope: &CostScope<'_>,
) -> Option<Expr> {
    if !st.env.inline_cost.may_save_boundary(e, scope) {
        return None;
    }
    for (param_name, dict_arg) in callee.dicts.iter().zip(raw.dicts) {
        if !dict_is_pure(dict_arg, count_given_uses(&callee.body, param_name)) {
            return None;
        }
    }
    let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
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
                InlinePolicy::CostTrial,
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

    let savings = st.env.inline_cost.boundary_savings(e, &trial, scope);
    let growth = after_nodes.saturating_sub(before_nodes);
    let outcome = classify_cost_trial(st, growth, savings);
    if st.trial_depth == 0 {
        record_cost_trial(
            st,
            e,
            raw,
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

fn classify_cost_trial(st: &WalkState<'_, '_>, growth: u32, savings: u32) -> InlineDecisionOutcome {
    if savings == 0 {
        InlineDecisionOutcome::DeclinedCost
    } else if growth > st.env.budget.max_call_growth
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
fn record_cost_trial(
    st: &mut WalkState<'_, '_>,
    e: &Expr,
    raw: &RawCall<'_>,
    outcome: InlineDecisionOutcome,
    before_nodes: u32,
    after_nodes: u32,
    growth: u32,
    savings: u32,
) {
    match outcome {
        InlineDecisionOutcome::Accepted => {
            st.stats.inline_node_growth += growth;
            st.stats.calls_inlined += 1;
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
    }
    st.record_decision(make_inline_decision(
        e.span,
        raw,
        InlinePolicy::CostTrial,
        outcome,
        before_nodes,
        Some(after_nodes),
        savings,
    ));
}

fn make_inline_decision(
    span: flick_ir::Span,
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
