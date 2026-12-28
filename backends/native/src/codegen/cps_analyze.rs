//! Selective suspension classification and deterministic effect/op ID hashing (`#2532`).
//!
//! Computes the exact set of unhandled `(effect, op)` pairs reachable from each
//! function in a [`SpecializedProgram`], incorporating
//! [`TypedMemoryProgram::suspension_sites`] from `#2529`/`#2530` when attached.
//! Functions whose unhandled effect set is empty stay 100% direct with zero CPS
//! frame overhead — including functions that locally handle suspending callees.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecHandler, SpecStmt, SpecializedProgram, SymbolId,
};
use flick_ir::memory::{SuspensionClass, TypedMemoryProgram};

use super::pattern::collect_inline_handlers;

/// `(effect_name, op_name)` key identifying a single algebraic effect operation.
pub type EffectOp = (String, String);

/// Module-wide selective CPS classification plan.
#[derive(Debug, Default)]
pub struct CpsPlan {
    /// Exact unhandled `(effect, op)` pairs reachable from each function.
    pub fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>>,
    /// Functions that may suspend via at least one unhandled/non-inlineable effect.
    pub may_suspend: BTreeSet<SymbolId>,
    /// Built-in POSIX host services lowered directly without selective CPS frames.
    pub direct_host_services: BTreeSet<String>,
    /// Suspension summary imported from `#2529` `TypedMemoryProgram::suspension_sites` when present.
    pub memory_ir_may_suspend_count: usize,
}

impl CpsPlan {
    /// Classifies every function in `specialized` by fixed-point reachability over
    /// genuine suspension sites (excluding closed pure scalar tail-resume handlers).
    #[must_use]
    pub fn build(
        specialized: &SpecializedProgram,
        typed_memory: Option<&TypedMemoryProgram>,
    ) -> Self {
        Self::build_for_profile(specialized, typed_memory, BTreeSet::new())
    }

    /// Classifies every function while treating un-overridden `direct_host_services`
    /// as direct synchronous host calls rather than CPS suspension points.
    #[must_use]
    pub fn build_for_profile(
        specialized: &SpecializedProgram,
        typed_memory: Option<&TypedMemoryProgram>,
        direct_host_services: BTreeSet<String>,
    ) -> Self {
        let memory_ir_may_suspend_count = typed_memory.map_or(0, |tm| {
            tm.suspension_sites
                .values()
                .filter(|s| s.class == SuspensionClass::MaySuspend)
                .count()
        });

        let mut fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>> = BTreeMap::new();
        let mut call_edges: BTreeMap<SymbolId, Vec<(SymbolId, BTreeSet<EffectOp>)>> =
            BTreeMap::new();

        for (sym, def) in &specialized.definitions {
            let body = match &def.body.kind {
                SpecExprKind::Lambda { body, .. } => body.as_ref(),
                _ => &def.body,
            };
            let mut covered = BTreeSet::new();
            let mut direct_ops = BTreeSet::new();
            let mut edges = Vec::new();
            scan_expr_effects(
                body,
                &direct_host_services,
                &mut covered,
                &mut direct_ops,
                &mut edges,
            );
            fn_effects.insert(sym.clone(), direct_ops);
            call_edges.insert(sym.clone(), edges);
        }

        // Fixed-point propagation: callee's unhandled effects minus the handler set
        // active at the call site propagate into the caller.
        loop {
            let mut changed = false;
            for (sym, edges) in &call_edges {
                let mut additions = Vec::new();
                for (callee, covered_at_call) in edges {
                    if let Some(callee_ops) = fn_effects.get(callee) {
                        for op in callee_ops {
                            if !covered_at_call.contains(op) {
                                additions.push(op.clone());
                            }
                        }
                    }
                }
                if let Some(caller_ops) = fn_effects.get_mut(sym) {
                    for op in additions {
                        if caller_ops.insert(op) {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let may_suspend: BTreeSet<SymbolId> = fn_effects
            .iter()
            .filter(|(_, ops)| !ops.is_empty())
            .map(|(sym, _)| sym.clone())
            .collect();

        Self {
            fn_effects,
            may_suspend,
            direct_host_services,
            memory_ir_may_suspend_count,
        }
    }

    /// Returns `true` if `sym` may suspend and requires a selective-CPS step entry.
    #[must_use]
    pub fn fn_may_suspend(&self, sym: &SymbolId) -> bool {
        self.may_suspend.contains(sym)
    }

    /// Returns `true` if `expr` may reach a genuine suspension point whose effect
    /// is not in `covered`.
    #[must_use]
    pub fn expr_may_suspend(&self, expr: &SpecExpr, covered: &BTreeSet<EffectOp>) -> bool {
        expr_may_suspend_inner(expr, &self.direct_host_services, covered, &self.fn_effects)
    }

    /// Returns `true` if `expr` contains a direct call to any `may_suspend` function.
    #[must_use]
    pub fn expr_calls_cps_fn(&self, expr: &SpecExpr) -> bool {
        expr_calls_cps_fn_inner(expr, &self.may_suspend)
    }

    /// Returns `true` if `stmt` may reach a genuine suspension point not in `covered`.
    #[must_use]
    pub fn stmt_may_suspend(&self, stmt: &SpecStmt, covered: &BTreeSet<EffectOp>) -> bool {
        match stmt {
            SpecStmt::Let { value, .. }
            | SpecStmt::Var { value, .. }
            | SpecStmt::Assign(_, value)
            | SpecStmt::Expr(value)
            | SpecStmt::Fun { value, .. } => self.expr_may_suspend(value, covered),
        }
    }
}

/// Deterministic FNV-1a 64-bit effect ID and 32-bit operation ID matching runtime dispatch.
#[must_use]
pub fn effect_op_ids(effect: &str, op: &str) -> (u64, u32) {
    let eff_id = fnv1a_64(effect.as_bytes());
    let op_id = fnv1a_32(op.as_bytes());
    (eff_id, op_id)
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 14_695_981_039_346_656_037;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(1_099_511_628_211);
    }
    hash
}

fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut hash: u32 = 2_166_136_261;
    for &b in bytes {
        hash ^= u32::from(b);
        hash = hash.wrapping_mul(16_777_619);
    }
    hash
}

/// Checks if a `Handle` qualifies for zero-allocation closed pure scalar inline lowering.
#[must_use]
pub fn handler_is_inline_pure(handler: &SpecHandler, span: flick_ir::Span) -> bool {
    handler.ret.is_none()
        && handler.errors.is_empty()
        && collect_inline_handlers(&handler.effects, span).is_ok()
}

#[expect(
    clippy::too_many_lines,
    reason = "walks every SpecExprKind variant to collect unhandled effect operations and call edges"
)]
fn scan_expr_effects(
    expr: &SpecExpr,
    direct_host: &BTreeSet<String>,
    covered: &mut BTreeSet<EffectOp>,
    direct_ops: &mut BTreeSet<EffectOp>,
    edges: &mut Vec<(SymbolId, BTreeSet<EffectOp>)>,
) {
    match &expr.kind {
        SpecExprKind::Perform { effect, op, .. } => {
            let key = (effect.clone(), op.clone());
            if !covered.contains(&key) && !direct_host.contains(effect) {
                direct_ops.insert(key);
            }
        }
        SpecExprKind::CallDirect { target, .. } => {
            edges.push((target.clone(), covered.clone()));
        }
        SpecExprKind::Handle(h) => {
            let mut added = Vec::new();
            for eff in &h.effects {
                for op in &eff.operations {
                    let key = (eff.effect.clone(), op.name.clone());
                    if covered.insert(key.clone()) {
                        added.push(key);
                    }
                }
            }
            scan_expr_effects(&h.body, direct_host, covered, direct_ops, edges);
            for k in added {
                covered.remove(&k);
            }
            if let Some(r) = &h.ret {
                scan_expr_effects(r, direct_host, covered, direct_ops, edges);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    scan_expr_effects(&op.function, direct_host, covered, direct_ops, edges);
                }
            }
            for arm in &h.errors {
                scan_expr_effects(&arm.body, direct_host, covered, direct_ops, edges);
            }
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg) => {
            scan_expr_effects(func, direct_host, covered, direct_ops, edges);
            scan_expr_effects(arg, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            scan_expr_effects(e, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::If(c, t, e) => {
            scan_expr_effects(c, direct_host, covered, direct_ops, edges);
            scan_expr_effects(t, direct_host, covered, direct_ops, edges);
            scan_expr_effects(e, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                let val = stmt_value(s);
                scan_expr_effects(val, direct_host, covered, direct_ops, edges);
            }
            scan_expr_effects(tail, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::Match(scrut, arms) => {
            scan_expr_effects(scrut, direct_host, covered, direct_ops, edges);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    scan_expr_effects(g, direct_host, covered, direct_ops, edges);
                }
                scan_expr_effects(&arm.body, direct_host, covered, direct_ops, edges);
            }
        }
        SpecExprKind::Loop { condition, body } => {
            scan_expr_effects(condition, direct_host, covered, direct_ops, edges);
            scan_expr_effects(body, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                scan_expr_effects(c, direct_host, covered, direct_ops, edges);
            }
            scan_expr_effects(body, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            scan_expr_effects(v, direct_host, covered, direct_ops, edges);
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            for e in es {
                scan_expr_effects(e, direct_host, covered, direct_ops, edges);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                scan_expr_effects(e, direct_host, covered, direct_ops, edges);
            }
        }
        SpecExprKind::Storage(_, args, _) => {
            for a in args {
                scan_expr_effects(a, direct_host, covered, direct_ops, edges);
            }
        }
        _ => {}
    }
}

fn expr_may_suspend_inner(
    expr: &SpecExpr,
    direct_host: &BTreeSet<String>,
    covered: &BTreeSet<EffectOp>,
    fn_effects: &BTreeMap<SymbolId, BTreeSet<EffectOp>>,
) -> bool {
    match &expr.kind {
        SpecExprKind::Perform { effect, op, .. } => {
            !covered.contains(&(effect.clone(), op.clone())) && !direct_host.contains(effect)
        }
        SpecExprKind::CallDirect { target, .. } => fn_effects
            .get(target)
            .is_some_and(|ops| ops.iter().any(|op| !covered.contains(op))),
        SpecExprKind::Handle(h) => {
            let mut next = covered.clone();
            for eff in &h.effects {
                for op in &eff.operations {
                    next.insert((eff.effect.clone(), op.name.clone()));
                }
            }
            expr_may_suspend_inner(&h.body, direct_host, &next, fn_effects)
                || h.ret
                    .as_ref()
                    .is_some_and(|r| expr_may_suspend_inner(r, direct_host, covered, fn_effects))
                || h.effects.iter().any(|eff| {
                    eff.operations.iter().any(|op| {
                        expr_may_suspend_inner(&op.function, direct_host, covered, fn_effects)
                    })
                })
                || h.errors
                    .iter()
                    .any(|a| expr_may_suspend_inner(&a.body, direct_host, covered, fn_effects))
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg) => {
            expr_may_suspend_inner(func, direct_host, covered, fn_effects)
                || expr_may_suspend_inner(arg, direct_host, covered, fn_effects)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            expr_may_suspend_inner(e, direct_host, covered, fn_effects)
        }
        SpecExprKind::If(c, t, e) => {
            expr_may_suspend_inner(c, direct_host, covered, fn_effects)
                || expr_may_suspend_inner(t, direct_host, covered, fn_effects)
                || expr_may_suspend_inner(e, direct_host, covered, fn_effects)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts
                .iter()
                .any(|s| expr_may_suspend_inner(stmt_value(s), direct_host, covered, fn_effects))
                || expr_may_suspend_inner(tail, direct_host, covered, fn_effects)
        }
        SpecExprKind::Match(scrut, arms) => {
            expr_may_suspend_inner(scrut, direct_host, covered, fn_effects)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| {
                        expr_may_suspend_inner(g, direct_host, covered, fn_effects)
                    }) || expr_may_suspend_inner(&a.body, direct_host, covered, fn_effects)
                })
        }
        SpecExprKind::Loop { condition, body } => {
            expr_may_suspend_inner(condition, direct_host, covered, fn_effects)
                || expr_may_suspend_inner(body, direct_host, covered, fn_effects)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_may_suspend_inner(c, direct_host, covered, fn_effects))
                || expr_may_suspend_inner(body, direct_host, covered, fn_effects)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            expr_may_suspend_inner(v, direct_host, covered, fn_effects)
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => es
            .iter()
            .any(|e| expr_may_suspend_inner(e, direct_host, covered, fn_effects)),
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .any(|(_, e)| expr_may_suspend_inner(e, direct_host, covered, fn_effects)),
        SpecExprKind::Storage(_, args, _) => args
            .iter()
            .any(|a| expr_may_suspend_inner(a, direct_host, covered, fn_effects)),
        _ => false,
    }
}

fn expr_calls_cps_fn_inner(expr: &SpecExpr, may_suspend: &BTreeSet<SymbolId>) -> bool {
    match &expr.kind {
        SpecExprKind::CallDirect { target, .. } => may_suspend.contains(target),
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg) => {
            expr_calls_cps_fn_inner(func, may_suspend) || expr_calls_cps_fn_inner(arg, may_suspend)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Dicts(e, _) => expr_calls_cps_fn_inner(e, may_suspend),
        SpecExprKind::If(c, t, e) => {
            expr_calls_cps_fn_inner(c, may_suspend)
                || expr_calls_cps_fn_inner(t, may_suspend)
                || expr_calls_cps_fn_inner(e, may_suspend)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts
                .iter()
                .any(|s| expr_calls_cps_fn_inner(stmt_value(s), may_suspend))
                || expr_calls_cps_fn_inner(tail, may_suspend)
        }
        SpecExprKind::Match(s, arms) => {
            expr_calls_cps_fn_inner(s, may_suspend)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_calls_cps_fn_inner(g, may_suspend))
                        || expr_calls_cps_fn_inner(&a.body, may_suspend)
                })
        }
        SpecExprKind::Loop { condition, body } => {
            expr_calls_cps_fn_inner(condition, may_suspend)
                || expr_calls_cps_fn_inner(body, may_suspend)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_calls_cps_fn_inner(c, may_suspend))
                || expr_calls_cps_fn_inner(body, may_suspend)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => expr_calls_cps_fn_inner(v, may_suspend),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().any(|e| expr_calls_cps_fn_inner(e, may_suspend))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .any(|(_, e)| expr_calls_cps_fn_inner(e, may_suspend)),
        SpecExprKind::Storage(_, args, _) => {
            args.iter().any(|a| expr_calls_cps_fn_inner(a, may_suspend))
        }
        _ => false,
    }
}

fn stmt_value(stmt: &SpecStmt) -> &SpecExpr {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => value,
    }
}
