//! Provenance of loops, handlers, functions and captured bodies, and of the
//! expressions without a rule of their own.

use std::collections::BTreeSet;

use flick_ir::{Expr, ExprKind};

use super::calls::collect_free_vars;
use super::{Analyzer, Env, Provenance};
use crate::ownership::{pat_binders, record_update_parts};

impl Analyzer<'_> {
    /// Evaluates code that runs any number of times: whatever it names, the
    /// next round may read again.
    pub(super) fn eval_repeated(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let mut again = live_after.clone();
        collect_free_vars(expr, &mut again);
        let mut round = env.clone();
        self.eval_plain_children(expr, &mut round, &again, in_sync_borrow);
        *env = env.join(&round);
        Provenance::Unknown
    }

    pub(super) fn eval_lambda(
        &mut self,
        params: &[flick_ir::Param],
        body: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        if !in_sync_borrow {
            let mut captured = BTreeSet::new();
            collect_free_vars(body, &mut captured);
            for p in params {
                for b in pat_binders(&p.pat) {
                    captured.remove(b);
                }
            }
            for cap in captured {
                if env.bindings.contains_key(&cap) {
                    if env.is_exclusive(&cap) {
                        self.plan.stats.declined_captured =
                            self.plan.stats.declined_captured.saturating_add(1);
                    }
                    env.mark_shared(&cap);
                }
            }
        }
        let mut inner_env = env.clone();
        for p in params {
            for b in pat_binders(&p.pat) {
                inner_env.bindings.insert(b.to_owned(), Provenance::Shared);
            }
        }
        if in_sync_borrow {
            // it runs once, here, on the locals themselves
            self.eval_expr(body, &mut inner_env, live_after, false);
            *env = env.join(&inner_env);
        } else {
            self.eval_expr(body, &mut inner_env, &BTreeSet::new(), false);
        }
        Provenance::Unknown
    }

    pub(super) fn eval_capture_body(&mut self, inner: &Expr, env: &mut Env) -> Provenance {
        let mut captured = BTreeSet::new();
        collect_free_vars(inner, &mut captured);
        for cap in captured {
            if env.bindings.contains_key(&cap) {
                if env.is_exclusive(&cap) {
                    self.plan.stats.declined_captured =
                        self.plan.stats.declined_captured.saturating_add(1);
                }
                env.mark_shared(&cap);
            }
        }
        let mut inner_env = env.clone();
        self.eval_expr(inner, &mut inner_env, &BTreeSet::new(), false);
        Provenance::Unknown
    }

    /// Evaluates the parts of an expression without a rule of its own.
    pub(super) fn eval_plain_children(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) {
        let mut parts = Vec::new();
        let mut stack = plain_children(expr);
        stack.reverse();
        while let Some((cur, keeps)) = stack.pop() {
            if evaluates_apart(cur) {
                parts.push((cur, keeps));
            } else {
                let mut next = plain_children(cur);
                next.reverse();
                stack.append(&mut next);
            }
        }
        self.eval_operands(&parts, env, live_after, in_sync_borrow);
    }
}

/// The parts of an expression without a rule of its own, in order, each with
/// whether the result may keep its value.
fn plain_children(expr: &Expr) -> Vec<(&Expr, bool)> {
    let keeps = !matches!(
        expr.kind,
        ExprKind::Binary(..) | ExprKind::Not(_) | ExprKind::Neg(..) | ExprKind::Ignore(_)
    );
    let mut out = Vec::new();
    expr.each_child(&mut |child| out.push((child, keeps)));
    out
}

/// Whether [`Analyzer::eval_expr`] has a rule for this expression.
fn evaluates_apart(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Update(..) | ExprKind::RecordOverlay(..) => record_update_parts(expr).is_some(),
        kind => matches!(
            kind,
            ExprKind::Record(_)
                | ExprKind::Tuple(_)
                | ExprKind::List(_)
                | ExprKind::Local(_)
                | ExprKind::Var(_)
                | ExprKind::Field(..)
                | ExprKind::Block(..)
                | ExprKind::If(..)
                | ExprKind::Match(..)
                | ExprKind::Loop { .. }
                | ExprKind::ControlLoop { .. }
                | ExprKind::Each { .. }
                | ExprKind::Handle(_)
                | ExprKind::Lambda { .. }
                | ExprKind::Task(_)
                | ExprKind::Generate { .. }
                | ExprKind::Storage(_)
                | ExprKind::App { .. }
        ),
    }
}
