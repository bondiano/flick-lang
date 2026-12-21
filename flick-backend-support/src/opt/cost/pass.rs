//! Single scoped AST walker driving unified call-site release inlining.
//!
//! Tracks lexical bindings (when target `InlineCost` is enabled), known-data
//! locals (for shape-driven elimination), and `taken_apart` consumer contexts
//! in one pass per step, while preserving `WithOwnerEvidence` and `Within`
//! owner boundaries.

use std::cell::RefCell;
use std::collections::HashSet;
use std::mem;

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
    if !contains_pure_app(body) {
        return false;
    }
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitKind {
    Normal,
    OwnerCallChildren,
}

struct EnterStep {
    expr: Expr,
    res_ctx: ResultContext,
    at_value_root: bool,
    taken_apart: bool,
    visit: VisitKind,
}

impl EnterStep {
    fn plain(expr: Expr, res_ctx: ResultContext) -> Self {
        Self {
            expr,
            res_ctx,
            at_value_root: false,
            taken_apart: false,
            visit: VisitKind::Normal,
        }
    }

    fn owner_call_children(expr: Expr) -> Self {
        Self {
            visit: VisitKind::OwnerCallChildren,
            ..Self::plain(expr, ResultContext::Natural)
        }
    }
}

struct ExitStep {
    parent: Expr,
    child_count: usize,
    res_ctx: ResultContext,
    taken_apart: bool,
    skip_decide: bool,
}

struct WalkStacks {
    /// `true` = pop `enters`; `false` = pop `exits`.
    ops: Vec<bool>,
    enters: Vec<EnterStep>,
    exits: Vec<ExitStep>,
    done: Vec<Expr>,
    children: Vec<Expr>,
}

impl WalkStacks {
    fn push_enter(&mut self, step: EnterStep) {
        self.enters.push(step);
        self.ops.push(true);
    }

    fn push_exit(
        &mut self,
        parent: Expr,
        child_count: usize,
        res_ctx: ResultContext,
        taken_apart: bool,
        skip_decide: bool,
    ) {
        self.exits.push(ExitStep {
            parent,
            child_count,
            res_ctx,
            taken_apart,
            skip_decide,
        });
        self.ops.push(false);
    }

    fn push_children(
        &mut self,
        mut expr: Expr,
        exit_ctx: (ResultContext, bool, bool),
        child_ctx: ResultContext,
    ) {
        take_children(&mut expr, &mut self.children);
        if self.children.is_empty() {
            self.done.push(expr);
        } else {
            self.push_exit(
                expr,
                self.children.len(),
                exit_ctx.0,
                exit_ctx.1,
                exit_ctx.2,
            );
            while let Some(child) = self.children.pop() {
                self.enters.push(EnterStep::plain(child, child_ctx));
                self.ops.push(true);
            }
        }
    }
}

fn take_children(expr: &mut Expr, out: &mut Vec<Expr>) {
    expr.each_child_mut(&mut |c| {
        let span = c.span;
        out.push(mem::replace(c, Expr::new(ExprKind::Lit(Lit::Unit), span)));
    });
}

fn step_enter(
    st: &mut WalkState<'_, '_>,
    mut enter: EnterStep,
    locals: &[(&str, LocalBinding<'_>)],
    data: &mut Vec<String>,
    stacks: &mut WalkStacks,
) -> bool {
    if enter.visit == VisitKind::OwnerCallChildren {
        stacks.push_children(
            enter.expr,
            (ResultContext::Natural, false, true),
            ResultContext::Natural,
        );
        return false;
    }
    if matches!(enter.expr.kind, ExprKind::WithOwnerEvidence(..)) {
        take_children(&mut enter.expr, &mut stacks.children);
        debug_assert_eq!(stacks.children.len(), 2);
        let call = stacks.children.pop().expect("WithOwnerEvidence call");
        let owner = stacks.children.pop().expect("WithOwnerEvidence owner");
        stacks.push_exit(enter.expr, 2, enter.res_ctx, enter.taken_apart, true);
        stacks.push_enter(EnterStep::owner_call_children(call));
        stacks.push_enter(EnterStep::plain(owner, ResultContext::Natural));
        return false;
    }
    if matches!(enter.expr.kind, ExprKind::Within(..)) {
        take_children(&mut enter.expr, &mut stacks.children);
        debug_assert_eq!(stacks.children.len(), 1);
        let call = stacks.children.pop().expect("Within call");
        stacks.push_exit(enter.expr, 1, enter.res_ctx, enter.taken_apart, true);
        stacks.push_enter(EnterStep::owner_call_children(call));
        return false;
    }
    if st.mode != WalkMode::FastOnly {
        if matches!(
            enter.expr.kind,
            ExprKind::Lambda { .. } | ExprKind::Block(..) | ExprKind::Match(..)
        ) {
            let changed = walk_structured(
                st,
                &mut enter.expr,
                locals,
                data,
                enter.res_ctx,
                enter.at_value_root,
            );
            stacks.done.push(enter.expr);
            return changed;
        }
        if matches!(enter.expr.kind, ExprKind::If(..)) {
            take_children(&mut enter.expr, &mut stacks.children);
            debug_assert_eq!(stacks.children.len(), 3);
            let else_br = stacks.children.pop().expect("If else");
            let then_br = stacks.children.pop().expect("If then");
            let cond = stacks.children.pop().expect("If cond");
            stacks.push_exit(enter.expr, 3, enter.res_ctx, enter.taken_apart, true);
            stacks.push_enter(EnterStep::plain(else_br, enter.res_ctx));
            stacks.push_enter(EnterStep::plain(then_br, enter.res_ctx));
            stacks.push_enter(EnterStep::plain(cond, ResultContext::Natural));
            return false;
        }
        if matches!(enter.expr.kind, ExprKind::List(_) | ExprKind::Tuple(_)) {
            stacks.push_children(
                enter.expr,
                (enter.res_ctx, enter.taken_apart, true),
                ResultContext::Erased,
            );
            return false;
        }
    }
    stacks.push_children(
        enter.expr,
        (enter.res_ctx, enter.taken_apart, false),
        ResultContext::Natural,
    );
    false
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
    if !contains_pure_app(e) {
        return false;
    }
    let dummy = Expr::new(ExprKind::Lit(Lit::Unit), e.span);
    let root = mem::replace(e, dummy);
    let mut stacks = WalkStacks {
        ops: vec![true],
        enters: vec![EnterStep {
            expr: root,
            res_ctx,
            at_value_root,
            taken_apart,
            visit: VisitKind::Normal,
        }],
        exits: Vec::new(),
        done: Vec::new(),
        children: Vec::new(),
    };
    let mut changed = false;

    while let Some(is_enter) = stacks.ops.pop() {
        if is_enter {
            let enter = stacks.enters.pop().expect("matching enter");
            changed |= step_enter(st, enter, locals, data, &mut stacks);
        } else {
            let ExitStep {
                mut parent,
                child_count,
                res_ctx,
                taken_apart,
                skip_decide,
            } = stacks.exits.pop().expect("matching exit");
            let start = stacks.done.len() - child_count;
            let mut iter = stacks.done.drain(start..);
            parent.each_child_mut(&mut |c| {
                *c = iter.next().expect("child count matches each_child_mut");
            });
            debug_assert!(iter.next().is_none());
            drop(iter);
            if !skip_decide
                && matches!(
                    parent.kind,
                    ExprKind::App {
                        stage: Stage::Pure,
                        ..
                    }
                )
            {
                if st.mode == WalkMode::FastOnly {
                    let scope = CostScope {
                        module: st.env.lookup.module,
                        result_context: res_ctx,
                        locals: &[],
                    };
                    changed |= decide_call_site(st, &mut parent, &scope, &[], false, 0);
                } else {
                    let scope = CostScope {
                        module: st.env.lookup.module,
                        result_context: res_ctx,
                        locals,
                    };
                    changed |= decide_call_site(st, &mut parent, &scope, data, taken_apart, 0);
                }
            }
            stacks.done.push(parent);
        }
    }
    *e = stacks.done.pop().expect("root restored");
    debug_assert!(stacks.done.is_empty());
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
        _ => unreachable!("handled by walk_structured guard"),
    }
}

fn contains_pure_app(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if matches!(
            cur.kind,
            ExprKind::App {
                stage: Stage::Pure,
                ..
            }
        ) {
            return true;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    false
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
