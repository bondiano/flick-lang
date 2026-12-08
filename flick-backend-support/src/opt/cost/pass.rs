//! Scoped call-site walker and bounded trial simplifier for [`super::InlineCost`].

use std::collections::HashMap;

use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage, Stmt};
use flick_ir::{Dict, TypeRef};

use super::candidates::{CostCallee, CostLookup};
use super::{CostScope, InlineBudget, InlineCost, LocalBinding, ModuleInlineStats, ResultContext};
use crate::opt::eval::PrimitiveEval;
use crate::opt::specialize::instantiate;
use crate::opt::types::match_type;
use crate::opt::walk::{Arity, respan, size};
use crate::opt::{devirt, inline, known, shape, simplify_with};

pub(super) struct PassEnv<'a> {
    pub lookup: &'a CostLookup<'a>,
    pub foreign: &'a inline::Foreign<'a>,
    pub arities: Arity<'a>,
    pub lang: &'a Known<'a>,
    pub primitives: &'a dyn PrimitiveEval,
    pub inline_cost: &'a dyn InlineCost,
    pub budget: InlineBudget,
    pub preserve_types: bool,
}

#[derive(Clone, Copy)]
pub(in crate::opt) enum ItemMode {
    Value,
    Destructure,
    InstanceMethod,
}

struct WalkState<'p, 's> {
    env: &'p PassEnv<'p>,
    fresh: &'s mut usize,
    stats: &'s mut ModuleInlineStats,
    trial_depth: u8,
    active: &'s mut Vec<(String, String)>,
}

/// Runs cost-driven inlining on one top-level item body `body`.
pub(super) fn inline_body(
    body: &mut Expr,
    mode: ItemMode,
    env: &PassEnv<'_>,
    fresh: &mut usize,
    stats: &mut ModuleInlineStats,
) -> bool {
    let (res_ctx, at_value_root) = match mode {
        ItemMode::Value => (ResultContext::Natural, true),
        ItemMode::Destructure => (ResultContext::Natural, false),
        ItemMode::InstanceMethod => (ResultContext::Erased, false),
    };
    let mut active = Vec::new();
    let mut walker = WalkState {
        env,
        fresh,
        stats,
        trial_depth: 0,
        active: &mut active,
    };
    walk_expr(&mut walker, body, &[], res_ctx, at_value_root)
}

fn walk_expr(
    st: &mut WalkState<'_, '_>,
    e: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    res_ctx: ResultContext,
    at_value_root: bool,
) -> bool {
    if let ExprKind::WithOwnerEvidence(owner, call) = &mut e.kind {
        let mut changed = walk_expr(st, owner, locals, ResultContext::Natural, false);
        call.each_child_mut(&mut |c| {
            changed |= walk_expr(st, c, locals, ResultContext::Natural, false);
        });
        return changed;
    }
    if let ExprKind::Within(_, call) = &mut e.kind {
        let mut changed = false;
        call.each_child_mut(&mut |c| {
            changed |= walk_expr(st, c, locals, ResultContext::Natural, false);
        });
        return changed;
    }
    if matches!(
        e.kind,
        ExprKind::Lambda { .. }
            | ExprKind::Block(..)
            | ExprKind::Match(..)
            | ExprKind::If(..)
            | ExprKind::List(_)
            | ExprKind::Tuple(_)
    ) {
        return walk_structured(st, e, locals, res_ctx, at_value_root);
    }
    let mut changed = false;
    e.each_child_mut(&mut |c| {
        changed |= walk_expr(st, c, locals, ResultContext::Natural, false);
    });
    let scope = CostScope {
        module: st.env.lookup.module,
        result_context: res_ctx,
        locals,
    };
    changed | try_inline_call(st, e, &scope)
}

fn walk_structured(
    st: &mut WalkState<'_, '_>,
    e: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    res_ctx: ResultContext,
    at_value_root: bool,
) -> bool {
    match &mut e.kind {
        ExprKind::Lambda { params, body } => {
            let mut scoped = Vec::with_capacity(locals.len() + params.len());
            scoped.extend_from_slice(locals);
            for p in &*params {
                push_param_bindings(p, at_value_root, &mut scoped);
            }
            let inner = if at_value_root {
                ResultContext::Natural
            } else {
                ResultContext::Erased
            };
            walk_expr(st, body, &scoped, inner, false)
        }
        ExprKind::Block(stmts, result) => walk_block(st, stmts, result, locals, res_ctx),
        ExprKind::Match(scrutinee, arms) => {
            let mut changed = walk_expr(st, scrutinee, locals, ResultContext::Natural, false);
            for arm in arms {
                let mut scoped = Vec::with_capacity(locals.len() + 4);
                scoped.extend_from_slice(locals);
                push_pat_bindings(&arm.pat, &arm.binder_types, scrutinee, &mut scoped);
                if let Some(guard) = &mut arm.guard {
                    changed |= walk_expr(st, guard, &scoped, ResultContext::Natural, false);
                }
                changed |= walk_expr(st, &mut arm.body, &scoped, res_ctx, false);
            }
            changed
        }
        ExprKind::If(cond, then_br, else_br) => {
            let c1 = walk_expr(st, cond, locals, ResultContext::Natural, false);
            let c2 = walk_expr(st, then_br, locals, res_ctx, false);
            let c3 = walk_expr(st, else_br, locals, res_ctx, false);
            c1 | c2 | c3
        }
        ExprKind::List(items) | ExprKind::Tuple(items) => {
            let mut changed = false;
            for item in items {
                changed |= walk_expr(st, item, locals, ResultContext::Erased, false);
            }
            changed
        }
        _ => unreachable!("handled by walk_structured guard"),
    }
}

fn walk_block(
    st: &mut WalkState<'_, '_>,
    stmts: &mut [Stmt],
    result: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    res_ctx: ResultContext,
) -> bool {
    let mut changed = false;
    for i in 0..stmts.len() {
        let (prior, rest) = stmts.split_at_mut(i);
        let mut scoped = Vec::with_capacity(locals.len() + prior.len());
        scoped.extend_from_slice(locals);
        for s in &*prior {
            push_stmt_bindings(s, &mut scoped);
        }
        let inner = if matches!(&rest[0], Stmt::Fun { .. }) {
            ResultContext::Erased
        } else {
            ResultContext::Natural
        };
        let (Stmt::Let { value: v, .. }
        | Stmt::Var { value: v, .. }
        | Stmt::Assign(_, v)
        | Stmt::Expr(v)
        | Stmt::Fun { value: v, .. }) = &mut rest[0];
        changed |= walk_expr(st, v, &scoped, inner, false);
    }
    let mut scoped = Vec::with_capacity(locals.len() + stmts.len());
    scoped.extend_from_slice(locals);
    for s in &*stmts {
        push_stmt_bindings(s, &mut scoped);
    }
    changed | walk_expr(st, result, &scoped, res_ctx, false)
}

fn push_param_bindings<'a>(
    param: &'a Param,
    is_top: bool,
    out: &mut Vec<(&'a str, LocalBinding<'a>)>,
) {
    let mut names = Vec::new();
    param.pat.binders(&mut names);
    for name in names {
        let ty = param.binder_type(name).or(param.ty.as_ref());
        let binding = if is_top && matches!(param.pat, Pat::Bind(_)) {
            LocalBinding::TopParam(ty)
        } else {
            LocalBinding::ErasedParam(ty)
        };
        out.push((name, binding));
    }
}

fn push_stmt_bindings<'a>(stmt: &'a Stmt, out: &mut Vec<(&'a str, LocalBinding<'a>)>) {
    match stmt {
        Stmt::Let {
            pat: Pat::Bind(name),
            binder_types,
            value,
        } => {
            let ty = binder_types
                .iter()
                .find_map(|(n, t)| (n == name).then_some(t))
                .or(value.ty.as_ref());
            out.push((name.as_str(), LocalBinding::Let { ty, value }));
        }
        Stmt::Let {
            pat,
            binder_types,
            value,
        } => push_pat_bindings(pat, binder_types, value, out),
        Stmt::Var { name, ty, value } => {
            out.push((
                name.as_str(),
                LocalBinding::Var {
                    ty: ty.as_ref(),
                    value,
                },
            ));
        }
        Stmt::Fun { name, ty, .. } => {
            out.push((name.as_str(), LocalBinding::ErasedParam(ty.as_ref())));
        }
        Stmt::Assign(..) | Stmt::Expr(_) => {}
    }
}

fn push_pat_bindings<'a>(
    pat: &'a Pat,
    binder_types: &'a [(String, TypeRef)],
    scrutinee: &'a Expr,
    out: &mut Vec<(&'a str, LocalBinding<'a>)>,
) {
    if matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit)) {
        return;
    }
    let mut names = Vec::new();
    pat.binders(&mut names);
    for name in names {
        let binder_ty = binder_types
            .iter()
            .find_map(|(n, t)| (n == name).then_some(t));
        out.push((
            name,
            LocalBinding::Pattern {
                scrutinee,
                pat,
                binder_ty,
            },
        ));
    }
}

struct RawCall<'a> {
    module: &'a str,
    name: &'a str,
    type_args: &'a [TypeRef],
    dicts: &'a [Dict],
    args: Vec<&'a Expr>,
    piped: bool,
}

fn parse_raw_call(e: &Expr) -> Option<RawCall<'_>> {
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

fn dict_is_pure(dict: &Dict, given_uses: usize) -> bool {
    match dict {
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            (args.is_empty() || given_uses <= 1) && args.iter().all(|a| dict_is_pure(a, given_uses))
        }
        Dict::Super { dict, .. } => dict_is_pure(dict, given_uses),
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Primitive { .. }
        | Dict::Site { .. } => true,
        Dict::Error => false,
    }
}

fn count_given_uses(e: &Expr, param: &str) -> usize {
    fn in_dict(d: &Dict, param: &str) -> usize {
        match d {
            Dict::Given(g) => usize::from(g == param),
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().map(|a| in_dict(a, param)).sum()
            }
            Dict::Super { dict, .. } => in_dict(dict, param),
            _ => 0,
        }
    }
    let mut n = match &e.kind {
        ExprKind::Method { dict, .. } => in_dict(dict, param),
        ExprKind::Dicts(_, dicts) => dicts.iter().map(|d| in_dict(d, param)).sum(),
        _ => 0,
    };
    e.each_child(&mut |c| n += count_given_uses(c, param));
    n
}

fn try_inline_call(st: &mut WalkState<'_, '_>, e: &mut Expr, scope: &CostScope<'_>) -> bool {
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
    for (param_name, dict_arg) in callee.dicts.iter().zip(raw.dicts) {
        if !dict_is_pure(dict_arg, count_given_uses(&callee.body, param_name)) {
            return false;
        }
    }
    if !st.env.inline_cost.may_save_boundary(e, scope) {
        return false;
    }
    let mut trial_fresh = *st.fresh;
    let mut trial = build_trial_expr(e, &raw, callee, st.env, &mut trial_fresh);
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

    let savings = st.env.inline_cost.boundary_savings(e, &trial, scope);
    if savings == 0 {
        return false;
    }
    let before_nodes = u32::try_from(size(e)).unwrap_or(u32::MAX);
    let after_nodes = u32::try_from(size(&trial)).unwrap_or(u32::MAX);
    let growth = after_nodes.saturating_sub(before_nodes);
    let budget = st.env.budget;
    if growth > budget.max_call_growth
        || (st.trial_depth == 0
            && st.stats.inline_node_growth.saturating_add(growth) > budget.max_module_growth)
    {
        if st.trial_depth == 0 {
            st.stats.calls_declined_budget += 1;
        }
        return false;
    }
    *st.fresh = trial_fresh;
    *e = trial;
    if st.trial_depth == 0 {
        st.stats.inline_node_growth += growth;
        st.stats.calls_inlined += 1;
        st.stats.boundary_cost_saved += savings;
    }
    true
}

fn build_trial_expr(
    e: &Expr,
    raw: &RawCall<'_>,
    mut callee: CostCallee,
    env: &PassEnv<'_>,
    fresh: &mut usize,
) -> Expr {
    if raw.module != env.lookup.module {
        respan(&mut callee.body, e.span);
    }
    let inferred: Vec<TypeRef>;
    let type_args: &[TypeRef] =
        if !callee.type_params.is_empty() && raw.type_args.len() != callee.type_params.len() {
            inferred = infer_type_args(&callee, &raw.args, e.ty.as_ref());
            &inferred
        } else {
            raw.type_args
        };
    let (params, mut body) = inline::prepare_lambda(
        &callee.type_params,
        callee.params,
        callee.body,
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
        instantiate(&mut body, &given, env.lang, env.preserve_types);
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

fn reads_mutable_var(e: &Expr) -> bool {
    let mut found = matches!(e.kind, ExprKind::Var(_) | ExprKind::Storage(_));
    if !found {
        e.each_child(&mut |c| found |= reads_mutable_var(c));
    }
    found
}

fn can_subst_callable_arg(body: &Expr, param: &str, arg: &Expr) -> bool {
    if reads_mutable_var(arg) {
        return false;
    }
    match &arg.kind {
        ExprKind::Lambda { .. } => body.uses(param) <= 1 && !used_in_deferred(body, param),
        ExprKind::Record(fields)
            if !fields.is_empty()
                && fields
                    .iter()
                    .all(|(_, v)| matches!(v.kind, ExprKind::Lambda { .. })) =>
        {
            !used_in_deferred(body, param) && record_fields_read_at_most_once(body, param)
        }
        _ => false,
    }
}

fn used_in_deferred(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Lambda { .. }
        | ExprKind::Loop { .. }
        | ExprKind::ControlLoop { .. }
        | ExprKind::Generate { .. }
        | ExprKind::Each { .. }
        | ExprKind::Handle(_)
        | ExprKind::Task(_) => e.uses(name) > 0,
        _ => {
            let mut inside = false;
            e.each_child(&mut |c| inside |= used_in_deferred(c, name));
            inside
        }
    }
}

fn record_fields_read_at_most_once(body: &Expr, name: &str) -> bool {
    fn visit(e: &Expr, name: &str, seen: &mut Vec<String>, ok: &mut bool) {
        if !*ok {
            return;
        }
        if let ExprKind::Field(rec, rf) = &e.kind
            && matches!(&rec.kind, ExprKind::Local(l) if l == name)
        {
            if seen.contains(&rf.label) {
                *ok = false;
            } else {
                seen.push(rf.label.clone());
            }
            return;
        }
        if matches!(&e.kind, ExprKind::Local(l) if l == name) {
            *ok = false;
            return;
        }
        e.each_child(&mut |c| visit(c, name, seen, ok));
    }
    let mut seen = Vec::new();
    let mut ok = true;
    visit(body, name, &mut seen, &mut ok);
    ok
}

fn subst_local(e: &mut Expr, name: &str, replacement: &Expr) {
    if matches!(&e.kind, ExprKind::Local(l) if l == name) {
        *e = replacement.clone();
        return;
    }
    e.each_child_mut(&mut |c| subst_local(c, name, replacement));
}

fn infer_type_args(
    callee: &CostCallee,
    args: &[&Expr],
    result_ty: Option<&TypeRef>,
) -> Vec<TypeRef> {
    let mut matched = HashMap::new();
    for (param, arg) in callee.params.iter().zip(args) {
        if let (Some(pt), Some(at)) = (&param.ty, &arg.ty) {
            match_type(pt, at, &mut matched);
        }
    }
    if let (Some(bt), Some(rt)) = (&callee.body.ty, result_ty) {
        match_type(bt, rt, &mut matched);
    }
    callee
        .type_params
        .iter()
        .filter_map(|tp| matched.get(tp).cloned())
        .collect()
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
    for _ in 0..2 {
        let empty_shaped = HashMap::new();
        let mut changed = inline::shaped(
            trial,
            env.lookup.module,
            &empty_shaped,
            env.foreign,
            fresh,
            &mut Vec::new(),
            env.preserve_types,
        );
        if trial_depth == 0 {
            let empty_candidates = HashMap::new();
            changed |= inline::inline(
                trial,
                env.lookup.module,
                &empty_candidates,
                env.foreign,
                fresh,
                env.preserve_types,
            );
            let mut nested_stats = ModuleInlineStats::default();
            let mut nested = WalkState {
                env,
                fresh,
                stats: &mut nested_stats,
                trial_depth: trial_depth + 1,
                active,
            };
            changed |= walk_expr(
                &mut nested,
                trial,
                scope.locals,
                scope.result_context,
                false,
            );
        }
        changed |= known::branches(trial, fresh)
            | devirt::named_scrutinees(trial, fresh, env.lang, env.preserve_types)
            | shape::shapes(trial, fresh, env.primitives, env.preserve_types);
        if !changed {
            break;
        }
        simplify_with(trial, env.arities, env.lang, env.preserve_types);
    }
}
