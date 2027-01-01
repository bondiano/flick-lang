//! Module-level release pass driving bounded concrete evaluation over portable IR.
//!
//! Walks each item body with an immutable lexical environment of known pure
//! bindings, skipping doomed calls over dynamic operands in O(1), bounding
//! failed retries across rounds, and keeping independently successful inner
//! folds when an outer call declines.

mod analysis;
mod block;
mod outcome;
mod retry;
mod walk;

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, DefaultHasher};

use flick_ir::{Expr, ExprKind, ItemKind, Module, OptimizeMode, Pat};

pub use self::retry::RetryTracker;
use super::materialize::{MaterializeContext, expr_cost};
use super::pattern::{PatMatch, match_pat};
use super::telemetry::{
    BodyKey, EvalDecision, EvalDecisionKind, EvalDecisionOutcome, EvalTelemetry, callee_label,
};
use super::value::{DictEnv, Env, Value};
use super::{
    DefTable, EvalBudget, EvalConfig, EvalCounters, EvalOutcome, PrimitiveEval, StopReason,
    evaluate, evaluate_with_telemetry,
};
use crate::Known;
use crate::opt::walk::Arity;
use crate::opt::{Generics, bodies, cost, devirt};
use analysis::analyze_module;

/// Hint computed bottom-up while walking an expression: whether strict
/// evaluation of the expression could still produce a concrete [`Value`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Hint {
    /// Subexpressions have no known dynamic/failing strict dependency.
    Concrete,
    /// Expression contains a dynamic read, unsafe context, or failed strict subexpr.
    NonConcrete,
}

/// Outcome of attempting to evaluate and replace a compound expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EvalAttempt {
    /// Replaced the expression with a smaller/equivalent materialized IR tree.
    Replaced,
    /// Evaluated to a valid `Known` value that stayed unmaterialized (e.g. closure,
    /// large data, or already identical IR), so enclosing calls may still consume it.
    KnownKept,
    /// Evaluation stopped (dynamic read, trap, unknown op, unsafe context, budget, retry cap).
    Stopped,
}

/// Runs one round of bounded concrete evaluation across `module`.
/// Returns whether any expression in `module` was rewritten.
#[allow(clippy::too_many_arguments, reason = "pass state across rounds")]
pub fn run_module_pass(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    lookup: &devirt::Lookup<'_>,
    generics: Generics<'_>,
    lang: &Known<'_>,
    primitives: &dyn PrimitiveEval,
    config: &EvalConfig,
    module_steps_remaining: &mut u32,
    retries: &mut RetryTracker,
    counters: &mut EvalCounters,
) -> bool {
    let mod_name = module.name.clone();
    let inliner = cost::CostRound::foreign_only(&mod_name, generics);
    let mut fresh = 0;
    !run_module_pass_with_opt(
        module,
        exported,
        lookup,
        generics,
        generics,
        &inliner,
        &|_, _| None,
        lang,
        primitives,
        config,
        module_steps_remaining,
        retries,
        counters,
        None,
        &mut fresh,
        true,
        None,
    )
    .is_empty()
}

/// Runs one bounded concrete evaluation round across `module` (or only items
/// marked active in `active_items`), returning the exact indices of items whose
/// bodies were rewritten (#2554).
#[allow(clippy::too_many_arguments, reason = "pass state across rounds")]
pub(crate) fn run_module_pass_with_opt(
    module: &mut Module,
    exported: &dyn Fn(&str) -> bool,
    lookup: &devirt::Lookup<'_>,
    definitions: Generics<'_>,
    export_generics: Generics<'_>,
    inliner: &cost::CostRound<'_>,
    arities: Arity<'_>,
    lang: &Known<'_>,
    primitives: &dyn PrimitiveEval,
    config: &EvalConfig,
    module_steps_remaining: &mut u32,
    retries: &mut RetryTracker,
    counters: &mut EvalCounters,
    telemetry: Option<&mut EvalTelemetry>,
    fresh: &mut usize,
    preserve_types: bool,
    active_items: Option<&[bool]>,
) -> Vec<usize> {
    if *module_steps_remaining == 0 {
        return Vec::new();
    }
    if let Some(mask) = active_items
        && mask.iter().all(|&active| !active)
    {
        return Vec::new();
    }
    let defs = DefTable::build_with_exports(module, lookup, definitions, export_generics, lang);
    let body_labels = telemetry.as_ref().map(|_| defs.body_labels());
    let analysis = analyze_module(module, exported);
    let current_module = module.name.clone();
    let mat_ctx = MaterializeContext {
        current_module: &current_module,
        lang,
        visible_external_ctors: &analysis.visible_external_ctors,
    };

    let mut ctx = PassCtx {
        defs: &defs,
        body_labels: body_labels.as_ref(),
        lang,
        primitives,
        config,
        mat_ctx: &mat_ctx,
        export_generics,
        visible_external_globals: &analysis.visible_external_globals,
        inliner,
        arities,
        single_use_private: &analysis.single_use_private,
        module_steps_remaining,
        retries,
        counters,
        telemetry,
        fresh,
        preserve_types,
        compact: false,
        changed: false,
    };

    let mut changed_items = Vec::new();
    for (idx, item) in module.items.iter_mut().enumerate() {
        if active_items.is_some_and(|mask| !mask.get(idx).copied().unwrap_or(true)) {
            continue;
        }
        ctx.compact = item.optimize_mode() == Some(OptimizeMode::Size);
        let is_destructure = matches!(item.kind, ItemKind::Destructure { .. });
        ctx.changed = false;
        for body in bodies(item) {
            let hint = ctx.visit_expr(body, &Env::default(), false, 0);
            if is_destructure
                && hint == Hint::Concrete
                && matches!(body.kind, ExprKind::Global { .. })
            {
                let _ = ctx.try_eval_and_replace(body, &Env::default());
            }
        }
        if ctx.changed {
            changed_items.push(idx);
        }
    }
    changed_items
}

pub(super) struct PassCtx<'a, 'b> {
    pub(super) defs: &'a DefTable,
    pub(super) body_labels:
        Option<&'a HashMap<*const Expr, BodyKey, BuildHasherDefault<DefaultHasher>>>,
    pub(super) lang: &'a Known<'a>,
    pub(super) primitives: &'b dyn PrimitiveEval,
    pub(super) config: &'b EvalConfig,
    pub(super) mat_ctx: &'a MaterializeContext<'a>,
    pub(super) export_generics: Generics<'a>,
    pub(super) visible_external_globals: &'a HashSet<String>,
    pub(super) inliner: &'a cost::CostRound<'a>,
    pub(super) arities: Arity<'a>,
    pub(super) single_use_private: &'a HashMap<String, usize>,
    pub(super) module_steps_remaining: &'b mut u32,
    pub(super) retries: &'b mut RetryTracker,
    pub(super) counters: &'b mut EvalCounters,
    pub(super) telemetry: Option<&'b mut EvalTelemetry>,
    pub(super) fresh: &'b mut usize,
    pub(super) preserve_types: bool,
    compact: bool,
    pub(super) changed: bool,
}

impl<'a> PassCtx<'a, '_> {
    pub(super) fn bind_let_in_env<'e>(
        &mut self,
        pat: &'e Pat,
        rhs: &'e Expr,
        env: &Env<'e>,
    ) -> Option<Env<'e>>
    where
        'a: 'e,
    {
        let val = self.eval_for_env(rhs, env)?;
        let mut budget = self.new_trial_budget()?;
        let matched = match_pat(pat, val, &mut budget);
        let PatMatch::Matched(mut binds) = self.learned(&budget, matched)? else {
            return None;
        };
        let mut next = env.clone();
        while let Some((name, v)) = binds.pop() {
            next = next.with(name, v);
        }
        Some(next)
    }

    pub(super) fn eval_for_env<'e>(&mut self, expr: &'e Expr, env: &Env<'e>) -> Option<Value<'e>>
    where
        'a: 'e,
    {
        let mut budget = self.new_trial_budget()?;
        let outcome = evaluate(
            expr,
            self.defs,
            env.clone(),
            DictEnv::default(),
            self.lang,
            self.primitives,
            &mut budget,
        );
        let value = match outcome {
            EvalOutcome::Known(v) => Ok(v),
            EvalOutcome::Stopped(reason) => Err(reason),
        };
        self.learned(&budget, value)
    }

    /// Charges an evaluation that no decision records. A refusal means only that
    /// the value is not known, but the end of the module's steps ends the search.
    fn learned<T>(&mut self, budget: &EvalBudget, value: Result<T, StopReason>) -> Option<T> {
        *self.module_steps_remaining = budget.module_steps_remaining;
        value
            .inspect_err(|&reason| {
                if reason == StopReason::ModuleBudget {
                    self.counters.record_stop(reason);
                }
            })
            .ok()
    }

    pub(super) fn new_trial_budget(&mut self) -> Option<EvalBudget> {
        if *self.module_steps_remaining == 0 {
            self.counters.record_stop(StopReason::ModuleBudget);
            return None;
        }
        Some(EvalBudget::new(self.config, *self.module_steps_remaining))
    }

    /// Tries to evaluate a call site `e` and replace it if materialization and
    /// profitability succeed. Returns `Hint::Concrete` when replaced OR when
    /// evaluation produced a valid `Known` value (even if not materialized).
    pub(super) fn try_eval_call_site<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>) -> Hint
    where
        'a: 'e,
    {
        if matches!(e.pure_spine().0.kind, ExprKind::Con(_)) {
            return Hint::Concrete;
        }
        match self.try_eval_expr(e, env, true) {
            EvalAttempt::Replaced | EvalAttempt::KnownKept => Hint::Concrete,
            EvalAttempt::Stopped => Hint::NonConcrete,
        }
    }

    /// Tries to evaluate a non-call compound expression (`If`, `Match`, `Field`,
    /// `Update`, `Block`, `Binary`, `Neg`, `Not`, `Ignore`).
    pub(super) fn try_eval_and_replace<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>) -> EvalAttempt
    where
        'a: 'e,
    {
        self.try_eval_expr(e, env, false)
    }

    fn record_early_skip(
        &mut self,
        e: &Expr,
        kind: EvalDecisionKind,
        orig_nodes: u32,
        reason: StopReason,
    ) {
        self.counters.record_stop(reason);
        if let Some(t) = self.telemetry.as_deref_mut() {
            t.record_trial(EvalDecision {
                span: e.span,
                kind,
                callee: callee_label(e),
                outcome: EvalDecisionOutcome::Declined(reason),
                steps: 0,
                constructed_bytes: 0,
                peak_frame_depth: 0,
                orig_nodes,
                residual_nodes: None,
                residual_bytes: None,
            });
        }
    }

    fn try_eval_expr<'e>(
        &mut self,
        e: &'e mut Expr,
        env: &Env<'e>,
        credit_removed_def: bool,
    ) -> EvalAttempt
    where
        'a: 'e,
    {
        let span = e.span;
        let kind = if credit_removed_def {
            EvalDecisionKind::CallSite
        } else {
            EvalDecisionKind::Compound
        };
        let orig = expr_cost(e);
        if *self.module_steps_remaining == 0 {
            self.record_early_skip(e, kind, orig.nodes, StopReason::ModuleBudget);
            return EvalAttempt::Stopped;
        }
        if self.retries.should_skip(e, orig.nodes, self.config) {
            self.record_early_skip(e, kind, orig.nodes, StopReason::RetryCap);
            return EvalAttempt::Stopped;
        }
        let callee = self.telemetry.as_ref().and_then(|_| callee_label(e));
        let removed_credit = if credit_removed_def {
            self.removed_def_credit(e)
        } else {
            0
        };
        let steps_before = *self.module_steps_remaining;
        let mut budget = EvalBudget::new(self.config, steps_before);
        let (replacement, peak_depth) = {
            let (outcome, peak_depth) = evaluate_with_telemetry(
                e,
                self.defs,
                env.clone(),
                &DictEnv::default(),
                self.lang,
                self.primitives,
                &mut budget,
                self.body_labels,
                self.telemetry.as_deref_mut(),
            );
            *self.module_steps_remaining = budget.module_steps_remaining;
            let res = match outcome {
                EvalOutcome::Stopped(reason) => Err((reason, false, None)),
                EvalOutcome::Known(val) => {
                    self.materialize_outcome(e, env, orig, removed_credit, &val)
                }
            };
            (res, peak_depth)
        };
        let steps_used = steps_before.saturating_sub(budget.module_steps_remaining);
        let bytes_used = self
            .config
            .max_constructed_bytes
            .saturating_sub(budget.bytes_remaining);
        match replacement {
            Ok((mut new_expr, res_nodes, res_bytes)) => {
                if self.preserve_types && new_expr.ty.is_none() {
                    new_expr.ty.clone_from(&e.ty);
                }
                *e = new_expr;
                self.changed = true;
                self.counters.record_success();
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.record_trial(EvalDecision {
                        span,
                        kind,
                        callee,
                        outcome: EvalDecisionOutcome::Accepted,
                        steps: steps_used,
                        constructed_bytes: bytes_used,
                        peak_frame_depth: peak_depth,
                        orig_nodes: orig.nodes,
                        residual_nodes: Some(res_nodes),
                        residual_bytes: Some(res_bytes),
                    });
                }
                EvalAttempt::Replaced
            }
            Err((reason, evaluated_known, residual)) => {
                self.counters.record_stop(reason);
                if let Some(t) = self.telemetry.as_deref_mut() {
                    t.record_trial(EvalDecision {
                        span,
                        kind,
                        callee,
                        outcome: EvalDecisionOutcome::Declined(reason),
                        steps: steps_used,
                        constructed_bytes: bytes_used,
                        peak_frame_depth: peak_depth,
                        orig_nodes: orig.nodes,
                        residual_nodes: residual.map(|(n, _)| n),
                        residual_bytes: residual.map(|(_, b)| b),
                    });
                }
                if !evaluated_known || reason == StopReason::ResidualGrowth {
                    self.retries.record_failure(e, orig.nodes);
                }
                if evaluated_known {
                    EvalAttempt::KnownKept
                } else {
                    EvalAttempt::Stopped
                }
            }
        }
    }

    fn removed_def_credit(&self, e: &Expr) -> u32 {
        let mut head = e;
        while let ExprKind::App { func, .. } = &head.kind {
            head = func;
        }
        if let ExprKind::Dicts(inner, _) = &head.kind {
            head = inner;
        }
        if let ExprKind::Global { module, name, .. } = &head.kind
            && module == self.mat_ctx.current_module
        {
            return self
                .single_use_private
                .get(name.as_str())
                .copied()
                .map_or(0, |n| u32::try_from(n).unwrap_or(u32::MAX));
        }
        0
    }
}
