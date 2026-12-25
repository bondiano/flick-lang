//! Module-level dead-version transient session discovery (`List.fold_left`,
//! `List.fold_right`, self tail loops, and block dispatch).

use std::collections::HashSet;

use crate::Known;
use crate::ir::{Expr, ExprKind, ItemKind, Module, Param, Pat, Stage, Stmt};
use crate::tail::{Callee, Calls, Target, has_tail_call, jumpable, target as tail_target};

use super::ops::match_fold_call;
use super::safety::{check_linear_step, check_tail_body};
use super::{
    DeclineReason, FoldSessionPlan, TailSessionPlan, TransientCaps, TransientPlan, TransientStats,
    expr_key,
};

pub(super) struct Analyzer<'a> {
    pub(super) module_name: &'a str,
    pub(super) builtins: &'a [&'a Module],
    pub(super) lang: &'a Known<'a>,
    pub(super) caps: TransientCaps,
    pub(super) plan: TransientPlan,
    pub(super) claimed_exprs: HashSet<usize>,
}

/// Analyzes `module` for dead-version transient sessions under `caps`.
#[must_use]
pub fn analyze_module(
    module: &Module,
    builtins: &[&Module],
    lang: &Known<'_>,
    caps: TransientCaps,
) -> TransientPlan {
    if caps.is_empty() {
        return TransientPlan::empty();
    }
    let mut analyzer = Analyzer {
        module_name: &module.name,
        builtins,
        lang,
        caps,
        plan: TransientPlan::empty(),
        claimed_exprs: HashSet::new(),
    };
    for item in &module.items {
        if !item.allows_optimization() {
            continue;
        }
        match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                if dicts.is_empty()
                    && let ExprKind::Lambda { params, body: lam } = &body.kind
                {
                    let target = tail_target(&module.name, name);
                    analyzer.check_tail_function(body, target, params, lam);
                }
                analyzer.walk_expr(body);
            }
            ItemKind::Destructure { body, .. } => analyzer.walk_expr(body),
            ItemKind::Instance { methods, .. } => {
                for (_, m) in methods {
                    analyzer.walk_expr(m);
                }
            }
            ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    analyzer.plan
}

/// Computes deterministic per-module transient analysis statistics for
/// `OptimizeReport` without requiring external built-in module slices.
#[must_use]
pub fn analyze_module_stats(
    module: &Module,
    lang: &Known<'_>,
    caps: TransientCaps,
) -> TransientStats {
    analyze_module(module, &[], lang, caps).stats
}

impl Analyzer<'_> {
    pub(super) fn walk_expr(&mut self, e: &Expr) {
        let mut stack = vec![e];
        let mut children = Vec::new();
        while let Some(cur) = stack.pop() {
            if self.claimed_exprs.contains(&expr_key(cur)) {
                continue;
            }
            if self.try_fold_session(cur) {
                continue;
            }
            if let ExprKind::Block(stmts, res) = &cur.kind {
                self.analyze_block(cur, stmts, res);
                continue;
            }
            if self.try_nested_pipeline(cur) {
                continue;
            }
            cur.each_child(&mut |c| children.push(c));
            stack.extend(children.drain(..).rev());
        }
    }

    fn try_fold_session(&mut self, e: &Expr) -> bool {
        let Some(fold) = match_fold_call(e, self.lang) else {
            return false;
        };
        let Some((acc_param, body)) = peel_fold_lambda(fold.cb, fold.right) else {
            return false;
        };
        let Some(coll) = self.infer_collection_from_expr(body, acc_param, false) else {
            return false;
        };
        if !self.caps.supports(coll) {
            self.plan
                .stats
                .record_decline(DeclineReason::DisabledByTarget);
            return false;
        }
        match check_linear_step(
            body,
            acc_param,
            false,
            coll,
            self.builtins,
            self.module_name,
        ) {
            Ok(true) => {
                self.plan.folds.insert(
                    expr_key(e),
                    FoldSessionPlan {
                        collection: coll,
                        right: fold.right,
                        acc_param: acc_param.to_owned(),
                    },
                );
                if fold.right {
                    self.plan.stats.fold_right_sessions += 1;
                } else {
                    self.plan.stats.fold_left_sessions += 1;
                }
                self.walk_expr(fold.init);
                self.walk_expr(fold.xs);
                self.claim_linear_updates(body);
                true
            }
            Ok(false) => false,
            Err(reason) => {
                self.plan.stats.record_decline(reason);
                false
            }
        }
    }

    pub(super) fn check_tail_function(
        &mut self,
        _lam_expr: &Expr,
        target: Target,
        params: &[Param],
        body: &Expr,
    ) {
        if !jumpable(params, Calls::Direct) {
            return;
        }
        let members = [(target, params.len())];
        if !has_tail_call(body, &members, Calls::Direct) {
            return;
        }
        for (idx, param) in params.iter().enumerate() {
            let Pat::Bind(acc_name) = &param.pat else {
                continue;
            };
            if param.stage != Stage::Pure {
                continue;
            }
            let Some(coll) = self.infer_tail_param_collection(body, &members, idx, acc_name) else {
                continue;
            };
            if !self.caps.supports(coll) {
                self.plan
                    .stats
                    .record_decline(DeclineReason::DisabledByTarget);
                continue;
            }
            match check_tail_body(
                body,
                &members,
                idx,
                acc_name,
                coll,
                self.builtins,
                self.module_name,
            ) {
                Ok(true) => {
                    self.plan.tail_loops.insert(
                        expr_key(body),
                        TailSessionPlan {
                            collection: coll,
                            param_idx: idx,
                            param_name: acc_name.clone(),
                        },
                    );
                    self.plan.stats.tail_loop_sessions += 1;
                    self.claim_tail_updates(body, &members, idx);
                    return;
                }
                Ok(false) => {}
                Err(reason) => {
                    self.plan.stats.record_decline(reason);
                }
            }
        }
    }

    fn analyze_block(&mut self, block_expr: &Expr, stmts: &[Stmt], res: &Expr) {
        let block_key = expr_key(block_expr);
        // 1. Local self-tail-recursive `Stmt::Fun { rec: true }` definitions.
        for stmt in stmts {
            if let Stmt::Fun {
                name,
                rec: true,
                dicts,
                value,
                ..
            } = stmt
                && dicts.is_empty()
                && let ExprKind::Lambda { params, body } = &value.kind
            {
                let target = Target {
                    callee: Callee::Local(name.clone()),
                    dicts: Vec::new(),
                };
                self.check_tail_function(value, target, params, body);
            }
        }
        // 2. Uncaptured `Stmt::Var` (`let mut`) sessions.
        for (idx, stmt) in stmts.iter().enumerate() {
            let Stmt::Var { name, .. } = stmt else {
                continue;
            };
            self.try_let_mut_session(block_key, stmts, res, idx, name);
        }
        // 3. Single-use `Stmt::Let` update chains.
        let mut claimed_stmts = HashSet::new();
        for idx in 0..stmts.len() {
            if claimed_stmts.contains(&idx) {
                continue;
            }
            if let Some(chain) = self.try_let_chain(block_key, stmts, res, idx) {
                for &s in &chain.step_stmts {
                    claimed_stmts.insert(s);
                }
                if chain.result_is_step {
                    self.claimed_exprs.insert(expr_key(res));
                }
                self.plan.let_chains.insert((block_key, idx), chain);
                self.plan.stats.pipeline_sessions += 1;
            }
        }
        // 4. Recurse into remaining unclaimed expressions in statements and result.
        self.walk_block_remainder(stmts, res, &claimed_stmts);
    }
}

fn peel_fold_lambda(cb: &Expr, right: bool) -> Option<(&str, &Expr)> {
    let ExprKind::Lambda { params, body } = &cb.kind else {
        return None;
    };
    if params.len() == 2 && params[0].stage == Stage::Pure {
        let acc = if right { &params[1] } else { &params[0] };
        if let Pat::Bind(name) = &acc.pat {
            return Some((name.as_str(), body.as_ref()));
        }
    } else if params.len() == 1
        && params[0].stage == Stage::Pure
        && let ExprKind::Lambda {
            params: inner_params,
            body: inner_body,
        } = &body.kind
        && inner_params.len() == 1
    {
        let acc = if right { &inner_params[0] } else { &params[0] };
        if let Pat::Bind(name) = &acc.pat {
            return Some((name.as_str(), inner_body.as_ref()));
        }
    }
    None
}
