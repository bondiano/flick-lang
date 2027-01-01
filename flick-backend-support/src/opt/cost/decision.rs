//! Unified call-site decision engine: fast paths, shape-driven benefit proofs,
//! `@inline` / `@inline always` / `@inline never` hint enforcement, and bounded
//! speculative target boundary-cost trials.

use std::collections::HashMap;
use std::rc::Rc;

use crate::ir::{Expr, ExprKind, Pat, Stage, Stmt};
use flick_ir::{Dict, OptimizeMode, TypeRef};

use super::CostScope;
use super::candidates::{Callee, CalleeOrigin, DeclineReason, LookupEntry};
use super::pass::{PassEnv, WalkMode, WalkState};
use super::shape_signal::{
    SubstKind, evaluate_shape_benefit, gives_a_known_case, substitute_once,
    substitute_record_fields,
};
use super::trial::{make_inline_decision, try_inline_trial};
use crate::opt::eval::{InlineDecisionOutcome, InlinePolicy};
use crate::opt::inline;
use crate::opt::walk::{respan, size};

/// Maximum forwarding-wrapper unwind depth for small external fast paths
/// (`Option.as_void` -> `Option.as_` -> `Option.map`).
const MAX_EXTERNAL_UNWIND_DEPTH: u8 = 3;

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
/// 1. Cycle and `@inline never` / static eligibility guards.
/// 2. Cheap fast paths (`Projection`, `Small`, `SingleUsePrivate`) — zero
///    speculative trial work.
/// 3. Target-neutral shape benefits (single-use callable / callback-record
///    arguments, known-data scrutinees, taken-apart results, forwarding
///    wrappers).
/// 4. Bounded speculative trials for `@inline always`, a known case of a hinted
///    callee and target boundary cost (`InlineCost`), gated by strictly separate
///    work/retry (`InlineWorkBudget`) and code-size (`InlineBudget`) limits.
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
        if st.mode == WalkMode::Full && st.trial_depth == 0 && st.telemetry.is_some() {
            let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
            st.record_decision(make_inline_decision(
                e.span,
                &raw,
                InlinePolicy::HintAlways,
                InlineDecisionOutcome::DeclinedRecursive,
                before_nodes,
                None,
                0,
            ));
        }
        return false;
    }
    let callee = match st.env.lookup.lookup(raw.module, raw.name) {
        Some(LookupEntry::Candidate(callee)) => callee,
        // the code of another module is read only where the call may take it
        Some(LookupEntry::Cases(cases)) => match foreign_case(st, &raw, &cases, data) {
            Some(callee) => callee,
            None => return false,
        },
        Some(LookupEntry::Declined(reason)) => {
            record_declined(st, e, &raw, reason);
            return false;
        }
        None => return false,
    };
    if raw.args.len() != callee.params.len() || raw.dicts.len() != callee.dicts.len() {
        return false;
    }

    let is_own = callee.origin == CalleeOrigin::SameModule;
    let foreign_only_fast = matches!(
        st.mode,
        WalkMode::ForeignOnly | WalkMode::TrialNested | WalkMode::TrialLeaf
    );

    // Fast and shaped rewrites do not measure growth. For a size-sensitive
    // caller, defer them to the same simplified trial as larger candidates.
    let measure_size = st.optimize == Some(OptimizeMode::Size) && !callee.flags.is_always();
    // Tier 1: Cheap fast paths (zero speculative trial work, zero dict args).
    if !measure_size
        && callee.dicts.is_empty()
        && st.mode != WalkMode::TrialLeaf
        && (!foreign_only_fast || !is_own)
    {
        let allow_once = st.mode == WalkMode::FastOnly && st.trial_depth == 0;
        if let Some(reason) = classify_fast_path(&callee, raw.name, allow_once, st.env) {
            let is_external_body = callee.origin == CalleeOrigin::ExternalHinted;
            let active_key = (raw.module.to_owned(), raw.name.to_owned());
            let replacement = build_fast_replacement(st, e, &raw, &callee, reason);
            *e = replacement;
            // Unwind short chains of small external forwarding wrappers
            // (`Option.as_void` -> `Option.as_` -> `Option.map`) in the same
            // pass so shape-driven and scalarization decisions see the
            // underlying combinator immediately.
            if is_external_body && unwind_depth < MAX_EXTERNAL_UNWIND_DEPTH {
                let unwind_mode = match st.mode {
                    WalkMode::ForeignOnly | WalkMode::TrialNested => WalkMode::ForeignOnly,
                    _ => WalkMode::FastOnly,
                };
                st.active.push(active_key);
                unwind_fast(st, e, unwind_mode, unwind_depth + 1);
                st.active.pop();
            }
            return true;
        }
    }
    if st.mode == WalkMode::FastOnly {
        return false;
    }

    // Tier 2: Target-neutral shape-driven decisions (closure, branch, allocation wins).
    if !measure_size
        && callee.dicts.is_empty()
        && (!foreign_only_fast || !is_own)
        && let Some(subst) = evaluate_shape_benefit(&callee, &raw.args, data, taken_apart)
    {
        let replacement = build_shaped_replacement(st, e, &raw, &callee, subst);
        *e = replacement;
        return true;
    }

    // Tier 3: Bounded speculative trial for explicit hints, a known case that
    // may leave little of a large callee, and target cost.
    let try_always = callee.flags.is_always();
    let try_cost =
        (st.env.cost_enabled || st.optimize.is_some()) && callee.flags.is_cost_eligible();
    // a callee that the cost of a call is for is weighed by that cost alone
    let try_case = !try_always
        && !try_cost
        && callee.flags.has_cases()
        && st.may_try_a_case()
        && gives_a_known_case(&callee.takes_apart_params, &raw.args, data);
    if (!try_always && !try_cost && !try_case)
        || !matches!(st.mode, WalkMode::Full | WalkMode::TrialNested)
    {
        return false;
    }
    let Some(replacement) = try_inline_trial(st, e, &raw, &callee, scope, try_case) else {
        return false;
    };
    *e = replacement;
    true
}

/// The function of another module that the call may take, if the call names the
/// case of a parameter in `cases`.
fn foreign_case(
    st: &WalkState<'_, '_>,
    raw: &RawCall<'_>,
    cases: &[bool],
    data: &[String],
) -> Option<Rc<Callee>> {
    let known = st.may_try_a_case()
        && raw.args.len() == cases.len()
        && gives_a_known_case(cases, &raw.args, data);
    known.then(|| st.env.lookup.with_cases(raw.module, raw.name, cases))?
}

#[derive(Clone, Copy)]
enum FastReason {
    Projection,
    Small,
    SingleUsePrivate,
}

fn record_declined(st: &mut WalkState<'_, '_>, e: &Expr, raw: &RawCall<'_>, reason: DeclineReason) {
    if st.mode != WalkMode::Full || st.trial_depth != 0 || st.telemetry.is_none() {
        return;
    }
    let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
    let (policy, outcome) = match reason {
        DeclineReason::HintNever => (
            InlinePolicy::Small,
            InlineDecisionOutcome::DeclinedHintNever,
        ),
        DeclineReason::Recursive => (
            InlinePolicy::HintAlways,
            InlineDecisionOutcome::DeclinedRecursive,
        ),
        DeclineReason::Ineligible => (
            InlinePolicy::HintAlways,
            InlineDecisionOutcome::DeclinedIneligible,
        ),
        DeclineReason::Oversized => (
            InlinePolicy::HintAlways,
            InlineDecisionOutcome::DeclinedSizeBudget,
        ),
    };
    st.record_decision(make_inline_decision(
        e.span,
        raw,
        policy,
        outcome,
        before_nodes,
        None,
        0,
    ));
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
