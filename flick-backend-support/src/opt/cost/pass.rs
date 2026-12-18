//! Single scoped AST walker driving unified call-site release inlining.
//!
//! Tracks lexical bindings (when target `InlineCost` is enabled), known-data
//! locals (for shape-driven elimination), and `taken_apart` consumer contexts
//! in one pass per step, while preserving `WithOwnerEvidence` and `Within`
//! owner boundaries.

use std::cell::RefCell;
use std::collections::HashSet;

use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage, Stmt};
use flick_ir::TypeRef;

use super::candidates::CallLookup;
use super::decision::decide_call_site;
use super::shape_signal::{chooses_with_data, collect_matched_locals};
use super::{
    CostScope, InlineBudget, InlineCost, InlineWorkBudget, InlineWorkState, LocalBinding,
    ModuleInlineStats, ResultContext,
};
use crate::dict_norm::InstanceLookup;
use crate::opt::devirt::built;
use crate::opt::eval::{InlineDecision, InlineTelemetry, PrimitiveEval};
use crate::opt::walk::Arity;

pub(super) struct PassEnv<'a> {
    pub lookup: &'a CallLookup<'a>,
    pub consumed_once: &'a RefCell<HashSet<String>>,
    pub arities: Arity<'a>,
    pub lang: &'a Known<'a>,
    pub instances: &'a dyn InstanceLookup,
    pub primitives: &'a dyn PrimitiveEval,
    pub inline_cost: &'a dyn InlineCost,
    pub cost_enabled: bool,
    pub budget: InlineBudget,
    pub work_budget: InlineWorkBudget,
    pub preserve_types: bool,
}

#[derive(Clone, Copy)]
pub(in crate::opt) enum ItemMode {
    Value,
    Destructure,
    InstanceMethod,
}

/// Execution mode for the unified call-site walker.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum WalkMode {
    /// Pre-simplification fast pass: Tier 1 (`Projection`, `Small`, `SingleUsePrivate`) only.
    FastOnly,
    /// Full round pass: Tier 1 (`Projection`, `Small`), Tier 2 (shape), and Tier 3 (target cost).
    Full,
    /// Foreign-only simplification (for `eval` materialized closures): external Tier 1 + Tier 2.
    ForeignOnly,
    /// Depth-1 simplification inside a speculative trial: external Tier 1 + Tier 2 and nested Tier 3.
    TrialNested,
    /// Depth-2 leaf simplification inside a speculative trial: external Tier 2 only.
    TrialLeaf,
}

pub(super) struct WalkState<'p, 's> {
    pub env: &'p PassEnv<'p>,
    pub mode: WalkMode,
    pub fresh: &'s mut usize,
    pub stats: &'s mut ModuleInlineStats,
    pub work: &'s mut InlineWorkState,
    pub telemetry: Option<&'s mut InlineTelemetry>,
    pub trial_depth: u8,
    pub active: &'s mut Vec<(String, String)>,
}

impl WalkState<'_, '_> {
    #[inline(never)]
    pub(super) fn record_decision(&mut self, decision: InlineDecision) {
        if self.trial_depth != 0 || matches!(self.mode, WalkMode::ForeignOnly) {
            return;
        }
        if let Some(t) = self.telemetry.as_deref_mut() {
            t.record(decision);
        }
    }
}

/// Runs the unified call-site walker on one top-level item body `body`.
#[expect(clippy::too_many_arguments, reason = "internal pass boundary")]
pub(super) fn run_walk(
    body: &mut Expr,
    mode: ItemMode,
    walk_mode: WalkMode,
    env: &PassEnv<'_>,
    fresh: &mut usize,
    stats: &mut ModuleInlineStats,
    work: &mut InlineWorkState,
    telemetry: Option<&mut InlineTelemetry>,
) -> bool {
    let (res_ctx, at_value_root) = match mode {
        ItemMode::Value => (ResultContext::Natural, true),
        ItemMode::Destructure => (ResultContext::Natural, false),
        ItemMode::InstanceMethod => (ResultContext::Erased, false),
    };
    let mut active = Vec::new();
    let mut walker = WalkState {
        env,
        mode: walk_mode,
        fresh,
        stats,
        work,
        telemetry,
        trial_depth: 0,
        active: &mut active,
    };
    let mut data = Vec::new();
    walk_expr(
        &mut walker,
        body,
        &[],
        &mut data,
        res_ctx,
        at_value_root,
        false,
    )
}

pub(super) fn walk_expr(
    st: &mut WalkState<'_, '_>,
    e: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    data: &mut Vec<String>,
    res_ctx: ResultContext,
    at_value_root: bool,
    taken_apart: bool,
) -> bool {
    if let ExprKind::WithOwnerEvidence(owner, call) = &mut e.kind {
        let mut changed = walk_expr(
            st,
            owner,
            locals,
            data,
            ResultContext::Natural,
            false,
            false,
        );
        call.each_child_mut(&mut |c| {
            changed |= walk_expr(st, c, locals, data, ResultContext::Natural, false, false);
        });
        return changed;
    }
    if let ExprKind::Within(_, call) = &mut e.kind {
        let mut changed = false;
        call.each_child_mut(&mut |c| {
            changed |= walk_expr(st, c, locals, data, ResultContext::Natural, false, false);
        });
        return changed;
    }
    if st.mode == WalkMode::FastOnly {
        let mut changed = false;
        e.each_child_mut(&mut |c| {
            changed |= walk_expr(st, c, &[], data, ResultContext::Natural, false, false);
        });
        if matches!(
            e.kind,
            ExprKind::App {
                stage: Stage::Pure,
                ..
            }
        ) {
            let scope = CostScope {
                module: st.env.lookup.module,
                result_context: res_ctx,
                locals: &[],
            };
            changed |= decide_call_site(st, e, &scope, &[], false, 0);
        }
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
        return walk_structured(st, e, locals, data, res_ctx, at_value_root);
    }
    let mut changed = false;
    e.each_child_mut(&mut |c| {
        changed |= walk_expr(st, c, locals, data, ResultContext::Natural, false, false);
    });
    if matches!(
        e.kind,
        ExprKind::App {
            stage: Stage::Pure,
            ..
        }
    ) {
        let scope = CostScope {
            module: st.env.lookup.module,
            result_context: res_ctx,
            locals,
        };
        changed |= decide_call_site(st, e, &scope, data, taken_apart, 0);
    }
    changed
}

fn track_locals(st: &WalkState<'_, '_>) -> bool {
    st.env.cost_enabled && matches!(st.mode, WalkMode::Full | WalkMode::TrialNested)
}

fn walk_structured(
    st: &mut WalkState<'_, '_>,
    e: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    data: &mut Vec<String>,
    res_ctx: ResultContext,
    at_value_root: bool,
) -> bool {
    let need_locals = track_locals(st);
    match &mut e.kind {
        ExprKind::Lambda { params, body } => {
            let inner = if at_value_root {
                ResultContext::Natural
            } else {
                ResultContext::Erased
            };
            if need_locals {
                let mut scoped = Vec::with_capacity(locals.len() + params.len());
                scoped.extend_from_slice(locals);
                for p in &*params {
                    push_param_bindings(p, at_value_root, &mut scoped);
                }
                walk_expr(st, body, &scoped, data, inner, false, false)
            } else {
                walk_expr(st, body, &[], data, inner, false, false)
            }
        }
        ExprKind::Block(stmts, result) => {
            walk_block(st, stmts, result, locals, data, res_ctx, need_locals)
        }
        ExprKind::Match(scrutinee, arms) => {
            let mut changed = walk_expr(
                st,
                scrutinee,
                locals,
                data,
                ResultContext::Natural,
                false,
                true,
            );
            for arm in arms {
                if need_locals {
                    let mut scoped = Vec::with_capacity(locals.len() + 4);
                    scoped.extend_from_slice(locals);
                    push_pat_bindings(&arm.pat, &arm.binder_types, scrutinee, &mut scoped);
                    if let Some(guard) = &mut arm.guard {
                        changed |= walk_expr(
                            st,
                            guard,
                            &scoped,
                            data,
                            ResultContext::Natural,
                            false,
                            false,
                        );
                    }
                    changed |= walk_expr(st, &mut arm.body, &scoped, data, res_ctx, false, false);
                } else {
                    if let Some(guard) = &mut arm.guard {
                        changed |=
                            walk_expr(st, guard, &[], data, ResultContext::Natural, false, false);
                    }
                    changed |= walk_expr(st, &mut arm.body, &[], data, res_ctx, false, false);
                }
            }
            changed
        }
        ExprKind::If(cond, then_br, else_br) => {
            let c1 = walk_expr(st, cond, locals, data, ResultContext::Natural, false, false);
            let c2 = walk_expr(st, then_br, locals, data, res_ctx, false, false);
            let c3 = walk_expr(st, else_br, locals, data, res_ctx, false, false);
            c1 | c2 | c3
        }
        ExprKind::List(items) | ExprKind::Tuple(items) => {
            let mut changed = false;
            for item in items {
                changed |= walk_expr(st, item, locals, data, ResultContext::Erased, false, false);
            }
            changed
        }
        _ => unreachable!("handled by walk_structured guard"),
    }
}

fn contains_pure_app(e: &Expr) -> bool {
    if matches!(
        e.kind,
        ExprKind::App {
            stage: Stage::Pure,
            ..
        }
    ) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| {
        if !found {
            found = contains_pure_app(c);
        }
    });
    found
}

fn is_stmt_taken_apart(stmt: &Stmt, matched_locals: &HashSet<String>) -> bool {
    match stmt {
        Stmt::Let {
            pat: Pat::Tuple(_) | Pat::Record(_) | Pat::Con(..),
            ..
        } => true,
        Stmt::Let {
            pat: Pat::Bind(name),
            ..
        } => matched_locals.contains(name.as_str()),
        _ => false,
    }
}

fn walk_block(
    st: &mut WalkState<'_, '_>,
    stmts: &mut [Stmt],
    result: &mut Expr,
    locals: &[(&str, LocalBinding<'_>)],
    data: &mut Vec<String>,
    res_ctx: ResultContext,
    need_locals: bool,
) -> bool {
    let matched_locals = collect_matched_locals(stmts, result);
    let mark = data.len();
    let mut changed = false;
    for i in 0..stmts.len() {
        let (prior, rest) = stmts.split_at_mut(i);
        let taken = is_stmt_taken_apart(&rest[0], &matched_locals);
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
        if contains_pure_app(v) {
            if need_locals {
                let mut scoped = Vec::with_capacity(locals.len() + prior.len());
                scoped.extend_from_slice(locals);
                for s in &*prior {
                    push_stmt_bindings(s, &mut scoped);
                }
                changed |= walk_expr(st, v, &scoped, data, inner, false, taken);
            } else {
                changed |= walk_expr(st, v, &[], data, inner, false, taken);
            }
        }
        if let Stmt::Let {
            pat: Pat::Bind(name),
            value: v,
            ..
        } = &rest[0]
            && (built(v) || chooses_with_data(v, data))
        {
            data.push(name.clone());
        }
    }
    if contains_pure_app(result) {
        if need_locals {
            let mut scoped = Vec::with_capacity(locals.len() + stmts.len());
            scoped.extend_from_slice(locals);
            for s in &*stmts {
                push_stmt_bindings(s, &mut scoped);
            }
            changed |= walk_expr(st, result, &scoped, data, res_ctx, false, false);
        } else {
            changed |= walk_expr(st, result, &[], data, res_ctx, false, false);
        }
    }
    data.truncate(mark);
    changed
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
