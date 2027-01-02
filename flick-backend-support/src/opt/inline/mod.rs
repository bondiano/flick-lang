//! Shared IR inlining primitives, purity guards, and hygiene helpers.
//!
//! All release call-site inlining decisions (small functions, single-use
//! private callees, projections, shape-driven combinators, forwarding wrappers,
//! and target [`super::cost::InlineCost`] boundary savings) are owned by the
//! unified call-site decision engine in [`super::cost`]. This module retains
//! the pure IR predicates and binder/hygiene helpers shared by `cost`, `beta`,
//! `fuse`, and `propagation`.

use super::types::subst_types;
use super::walk::rename;
use crate::ir::{Expr, ExprKind, Foreign as IrForeign, Lit, Param, Pat, Stage, Stmt};
use flick_ir::{FileId, Projection, Span, TypeRef};

/// Fast-path size budget for a body inlined at every saturated call, in IR nodes.
pub(super) const SMALL: usize = 8;

/// Fast-path size budget for a single-use private function, whose deletion
/// offsets the inlined body.
pub(super) const ONCE: usize = 320;

/// Size budget for a choosing body inlined where shape signals eliminate a
/// closure, branch, or intermediate allocation.
pub(super) const SHAPED: usize = 24;

/// Size budget for a non-matching built-in forwarding wrapper (such as
/// `Option.product`) inlined when given a known data or lambda argument.
pub(super) const WRAPPER: usize = 12;

/// The function a projection summary describes: `fun $read -> $read.l₁.…`,
/// typed as the summary says.
pub(super) fn summarized(summary: &Projection) -> (Vec<String>, Vec<Param>, Expr) {
    let span = Span::new(FileId::new(0), 0, 0);
    let x = "$read".to_owned();
    let mut body = Expr::new(ExprKind::Local(x.clone()), span);
    body.ty.clone_from(&summary.param);
    for label in &summary.path {
        body = body.read_field(label.clone(), span);
    }
    body.ty.clone_from(&summary.result);
    let binder_types = (summary.param.clone()).map_or_default(|t| vec![(x.clone(), t)]);
    let param = Param {
        pat: Pat::Bind(x),
        stage: Stage::Pure,
        ty: summary.param.clone(),
        binder_types,
    };
    (summary.type_params.clone(), vec![param], body)
}

/// Whether `foreign` carries host-sensitive context or barrier annotations that
/// forbid inlining callers across boundaries.
pub(super) fn is_sensitive_foreign(foreign: &IrForeign) -> bool {
    let a = &foreign.adapter;
    a.has_word("caller")
        || a.has_word("combat")
        || a.has_word("requires")
        || a.has_word("secret_result")
        || a.has_word("secret_sink")
        || a.has_word("secret_arg")
        || a.has_word_arg("metamethod", "observable")
        || a.has_word_arg("lookup", "dynamic")
}

pub(super) fn simple(p: &Pat) -> bool {
    matches!(p, Pat::Bind(_) | Pat::Wild | Pat::Lit(Lit::Unit))
}

/// Whether `e` has an `o?` of its own function, outside nested ones.
pub fn exits(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if matches!(cur.kind, ExprKind::Unwrap(_)) {
            return true;
        }
        if !matches!(cur.kind, ExprKind::Lambda { .. }) {
            cur.each_child(&mut |c| stack.push(c));
        }
    }
    false
}

/// Compact single-pass purity summary of a candidate callee body.
#[derive(Clone, Copy, Default)]
pub(super) struct PuritySummary(u8);

impl PuritySummary {
    const CONTEXT_BARRIER: u8 = 1 << 0;
    const DICT_OR_METHOD: u8 = 1 << 1;
    const MATCH: u8 = 1 << 2;
    const CON_MATCH: u8 = 1 << 3;

    pub(super) fn has_context_barrier(self) -> bool {
        (self.0 & Self::CONTEXT_BARRIER) != 0
    }

    fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }

    pub(super) fn plain_no_match(self) -> bool {
        !self.has(Self::CONTEXT_BARRIER | Self::DICT_OR_METHOD | Self::MATCH)
    }

    pub(super) fn plain_choosing(self) -> bool {
        !self.has(Self::CONTEXT_BARRIER | Self::DICT_OR_METHOD)
    }

    pub(super) fn plain_once(self) -> bool {
        !self.has(Self::CONTEXT_BARRIER | Self::DICT_OR_METHOD)
            && (!self.has(Self::MATCH) || self.has(Self::CON_MATCH))
    }

    pub(super) fn plain_for_cost(self) -> bool {
        !self.has_context_barrier()
    }
}

/// Computes all inlining purity flags of `e` in a single AST pass, stopping
/// early as soon as a hard context barrier (`Storage`, effects, loops, owners,
/// handlers, early returns) is found.
pub(super) fn analyze_purity(e: &Expr) -> PuritySummary {
    let mut out = PuritySummary::default();
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if !context_free_node(cur) {
            out.set(PuritySummary::CONTEXT_BARRIER);
            return out;
        }
        match &cur.kind {
            ExprKind::Dicts(..) | ExprKind::Method { .. } => {
                out.set(PuritySummary::DICT_OR_METHOD);
            }
            ExprKind::Match(_, arms) => {
                out.set(PuritySummary::MATCH);
                if !out.has(PuritySummary::CON_MATCH)
                    && arms.iter().any(|a| matches!(a.pat, Pat::Con(..)))
                {
                    out.set(PuritySummary::CON_MATCH);
                }
            }
            _ => {}
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    out
}

/// Whether `e` is free of context-dependent, effectful, looping, owner, or
/// storage constructs that cannot be inlined across scopes.
fn context_free_node(e: &Expr) -> bool {
    !matches!(
        &e.kind,
        ExprKind::ControlLoop { .. }
            | ExprKind::LoopExit { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Generate { .. }
            | ExprKind::Each { .. }
            | ExprKind::Yield(_)
            | ExprKind::Within(..)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(..)
            | ExprKind::Handle(_)
            | ExprKind::Task(_)
            | ExprKind::Await(_)
            | ExprKind::Abstract(..)
            | ExprKind::Lift(..)
            | ExprKind::Perform { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::Storage(_)
            | ExprKind::App {
                stage: Stage::Sync | Stage::Runtime,
                ..
            }
    )
}

pub(super) fn calls(e: &Expr, module: &str, name: &str) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if matches!(&cur.kind, ExprKind::Global { module: m, name: n, .. } if m == module && n == name)
        {
            return true;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    false
}

/// Whether `e` reads a mutable `Var` or touches a `Storage` operation.
pub(super) fn reads_mutable_var(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if matches!(cur.kind, ExprKind::Var(_) | ExprKind::Storage(_)) {
            return true;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    false
}

/// Whether `name` appears inside a deferred construct (lambda, loop, generator,
/// handler, or task) inside `e`.
pub(super) fn used_in_deferred(e: &Expr, name: &str) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Lambda { .. }
            | ExprKind::Loop { .. }
            | ExprKind::ControlLoop { .. }
            | ExprKind::Generate { .. }
            | ExprKind::Each { .. }
            | ExprKind::Handle(_)
            | ExprKind::Task(_) => {
                if cur.uses(name) > 0 {
                    return true;
                }
            }
            _ => cur.each_child(&mut |c| stack.push(c)),
        }
    }
    false
}

/// Instantiates type parameters and alpha-renames all binders of `(params, body)`
/// with a fresh `$i<N>` suffix to preserve hygiene across inlined copies.
pub(super) fn prepare_lambda(
    type_params: &[String],
    params: Vec<Param>,
    body: Expr,
    type_args: &[TypeRef],
    span: Span,
    fresh: &mut usize,
) -> (Vec<Param>, Box<Expr>) {
    *fresh += 1;
    let suffix = format!("$i{fresh}");
    let mut lambda = Expr::new(
        ExprKind::Lambda {
            params,
            body: Box::new(body),
        },
        span,
    );
    if !type_params.is_empty() && type_params.len() == type_args.len() {
        let subst: Vec<(&str, &TypeRef)> = type_params
            .iter()
            .map(String::as_str)
            .zip(type_args)
            .collect();
        subst_types(&mut lambda, &subst);
    }
    rename(&mut lambda, &suffix);
    let ExprKind::Lambda { params, body } = lambda.into_kind() else {
        unreachable!("a lambda stays one when renamed")
    };
    (params, body)
}

/// `let pat = value`, which takes the argument apart as the parameter does; a
/// `()` or `_` parameter only evaluates it.
pub(super) fn bind(param: &Param, value: Expr) -> Stmt {
    match &param.pat {
        Pat::Bind(name) => {
            let bt = param
                .binder_type(name)
                .cloned()
                .or_else(|| value.ty.clone())
                .map_or_default(|t| vec![(name.clone(), t)]);
            Stmt::let_typed(param.pat.clone(), bt, value)
        }
        pat if simple(pat) => Stmt::Expr(value),
        pat => Stmt::let_typed(pat.clone(), param.binder_types.clone(), value),
    }
}
