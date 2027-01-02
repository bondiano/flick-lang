//! Materialization, residual simplification, and closure profitability checks
//! for evaluated outcomes in the release pass (#1052).

use flick_ir::{Dict, Expr, ExprKind};

use super::PassCtx;
use crate::opt::eval::materialize::{
    ClosureContext, ExprCost, MaterializeLimits, Materialized, check_profitability,
    contains_callable, expr_cost, materialize, materialize_with_closures,
};
use crate::opt::eval::value::{Env, Value};
use crate::opt::eval::{EvalConfig, StopReason};
use crate::opt::{devirt, known, shape, simplify_with};

/// Scratch node cap while materializing unsimplified closure environments.
const SCRATCH_MAX_NODES: u32 = 512;
/// Scratch byte cap while materializing unsimplified closure environments.
const SCRATCH_MAX_BYTES: u32 = 4_096;

type MaterializeSuccess = (Expr, u32, u32);
type MaterializeFailure = (StopReason, bool, Option<(u32, u32)>);

impl<'a> PassCtx<'a, '_> {
    pub(super) fn materialize_outcome<'e>(
        &mut self,
        e: &'e Expr,
        env: &Env<'e>,
        orig: ExprCost,
        removed_credit: u32,
        val: &Value<'_>,
    ) -> Result<MaterializeSuccess, MaterializeFailure>
    where
        'a: 'e,
    {
        let limits = MaterializeLimits::from_config(self.config);
        if !contains_callable(val) {
            let mat = materialize(val, e.span, self.mat_ctx, limits)
                .map_err(|reason| (reason, true, None))?;
            let verdict = check_profitability(orig, &mat, removed_credit, self.config);
            return self.accept_residual(orig, mat, verdict);
        }
        if matches!(val, Value::Callable(_)) && !self.should_materialize_callable(e, env) {
            return Err((StopReason::Unmaterializable, true, None));
        }
        let scratch = MaterializeLimits {
            max_nodes: limits.max_nodes.max(SCRATCH_MAX_NODES),
            max_bytes: limits.max_bytes.max(SCRATCH_MAX_BYTES),
            max_depth: limits.max_depth,
        };
        let mut cctx = ClosureContext {
            fresh: self.fresh,
            export_generics: self.export_generics,
            visible_external_globals: self.visible_external_globals,
            names: self.names,
            preserve_types: self.preserve_types,
        };
        let mut mat = materialize_with_closures(val, e.span, self.mat_ctx, &mut cctx, scratch)
            .map_err(|reason| (reason, true, None))?;
        self.simplify_materialized(&mut mat.expr);
        if mat.expr == *e {
            return Err((StopReason::Unmaterializable, true, None));
        }
        let cost = expr_cost(&mat.expr);
        mat.nodes = cost.nodes;
        mat.bytes = cost.bytes;
        let verdict = if expr_contains_lambda(&mat.expr) {
            let credit = removed_credit.max(self.specialized_def_credit(e));
            check_closure_profitability(orig, &mat, credit, self.config)
        } else {
            check_profitability(orig, &mat, removed_credit, self.config)
        };
        self.accept_residual(orig, mat, verdict)
    }

    /// Check the final replacement, including any simplified closure. In a
    /// size-sensitive caller, even credit for a specialized definition cannot
    /// justify growing the expression or its literal payload.
    fn accept_residual(
        &self,
        orig: ExprCost,
        mat: Materialized,
        verdict: Result<(), StopReason>,
    ) -> Result<MaterializeSuccess, MaterializeFailure> {
        if self.compact && (mat.nodes > orig.nodes || mat.bytes > orig.bytes) {
            return Err((
                StopReason::ResidualGrowth,
                true,
                Some((mat.nodes, mat.bytes)),
            ));
        }
        verdict
            .map(|()| (mat.expr, mat.nodes, mat.bytes))
            .map_err(|reason| (reason, true, Some((mat.nodes, mat.bytes))))
    }

    fn should_materialize_callable<'e>(&mut self, e: &'e Expr, env: &Env<'e>) -> bool
    where
        'a: 'e,
    {
        if matches!(&e.kind, ExprKind::Field(..)) {
            return true;
        }
        let (head, args) = e.pure_spine();
        if !matches!(head.kind, ExprKind::Global { .. } | ExprKind::Lambda { .. })
            && self.is_composite_callable(head, env)
        {
            return true;
        }
        args.into_iter()
            .any(|arg| self.is_composite_callable(arg, env))
    }

    fn is_composite_callable<'e>(&mut self, sub: &'e Expr, env: &Env<'e>) -> bool
    where
        'a: 'e,
    {
        self.eval_for_env(sub, env)
            .is_some_and(|v| !matches!(v, Value::Callable(_)) && contains_callable(&v))
    }

    fn specialized_def_credit(&self, e: &Expr) -> u32 {
        let mut head = e;
        while let ExprKind::App { func, .. } = &head.kind {
            head = func;
        }
        if let ExprKind::Dicts(inner, _) = &head.kind {
            head = inner;
        }
        match &head.kind {
            ExprKind::Global { module, name, .. } => self
                .defs
                .value(module, name)
                .map_or(0, |(_, _, body, _)| expr_cost(body).nodes),
            ExprKind::Field(rec, _) => {
                if let ExprKind::Global { module, name, .. } = &rec.kind {
                    self.defs
                        .value(module, name)
                        .map_or(0, |(_, _, body, _)| expr_cost(body).nodes)
                } else {
                    0
                }
            }
            ExprKind::Method {
                dict: Dict::Instance { module, name, .. },
                name: method,
                ..
            } => self
                .defs
                .method(module, name, method)
                .map_or(0, |(_, body, _)| expr_cost(body).nodes),
            _ => 0,
        }
    }

    #[inline(never)]
    fn simplify_materialized(&mut self, expr: &mut Expr) {
        simplify_with(expr, self.arities, self.lang, self.preserve_types);
        for _ in 0..4 {
            let mut ch = self.inliner.run_foreign_only(
                expr,
                self.arities,
                self.lang,
                self.primitives,
                self.preserve_types,
                self.fresh,
            );
            ch |= known::branches(expr, self.fresh)
                | devirt::named_scrutinees(expr, self.fresh, self.lang, self.preserve_types)
                | shape::shapes(expr, self.fresh, self.primitives, self.preserve_types);
            if !ch {
                break;
            }
            simplify_with(expr, self.arities, self.lang, self.preserve_types);
        }
    }
}

fn expr_contains_lambda(root: &Expr) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if matches!(e.kind, ExprKind::Lambda { .. }) {
            return true;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    false
}

fn check_closure_profitability(
    orig: ExprCost,
    mat: &Materialized,
    credit: u32,
    config: &EvalConfig,
) -> Result<(), StopReason> {
    let max_nodes = config.max_materialized_nodes.saturating_mul(6);
    let max_growth = config.max_residual_node_growth.saturating_mul(4);
    let allowed_nodes = orig
        .nodes
        .saturating_add(credit.min(max_nodes))
        .saturating_add(max_growth);
    let max_bytes = config.max_materialized_bytes.saturating_mul(4);
    let allowed_bytes = orig
        .bytes
        .saturating_add(config.max_residual_byte_growth.saturating_mul(4));
    if mat.nodes > allowed_nodes
        || mat.nodes > max_nodes
        || mat.bytes > allowed_bytes
        || mat.bytes > max_bytes
    {
        return Err(StopReason::ResidualGrowth);
    }
    Ok(())
}
