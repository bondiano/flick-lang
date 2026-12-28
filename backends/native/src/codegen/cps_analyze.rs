//! Selective suspension classification and deterministic effect/op ID hashing (`#2532`).
//!
//! Computes the exact set of unhandled `(effect, op)` pairs reachable from each
//! function in a [`SpecializedProgram`], incorporating
//! [`TypedMemoryProgram::suspension_sites`] from `#2529`/`#2530` when attached.
//! Functions whose unhandled effect set is empty stay 100% direct with zero CPS
//! frame overhead — including functions that locally handle suspending callees.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecHandler, SpecStmt, SpecializedProgram, SymbolId, ValueRep,
};
use flick_ir::TypeRef;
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
    /// Consistent unboxed argument type observed at `Perform` sites per `(effect, op)`.
    pub op_arg_types: BTreeMap<EffectOp, Option<TypeRef>>,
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
        let mut op_arg_types: BTreeMap<EffectOp, Option<TypeRef>> = BTreeMap::new();

        for (sym, def) in &specialized.definitions {
            let body = match &def.body.kind {
                SpecExprKind::Lambda { body, .. } => body.as_ref(),
                _ => &def.body,
            };
            let mut ctx = ScanCtx {
                direct_host: &direct_host_services,
                covered: BTreeSet::new(),
                direct_ops: BTreeSet::new(),
                edges: Vec::new(),
                op_args: &mut op_arg_types,
            };
            ctx.scan(body);
            fn_effects.insert(sym.clone(), ctx.direct_ops);
            call_edges.insert(sym.clone(), ctx.edges);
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
            op_arg_types,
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
        self.susp(expr, covered)
    }

    /// Returns `true` if `expr` contains a direct call to any `may_suspend` function.
    #[must_use]
    pub fn expr_calls_cps_fn(&self, expr: &SpecExpr) -> bool {
        self.has_cps(expr)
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

struct ScanCtx<'a> {
    direct_host: &'a BTreeSet<String>,
    covered: BTreeSet<EffectOp>,
    direct_ops: BTreeSet<EffectOp>,
    edges: Vec<(SymbolId, BTreeSet<EffectOp>)>,
    op_args: &'a mut BTreeMap<EffectOp, Option<TypeRef>>,
}

impl ScanCtx<'_> {
    fn record_perform_arg(&mut self, effect: &str, op: &str, arg: &SpecExpr) {
        let raw = match &arg.kind {
            SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
            _ => arg,
        };
        let observed = match &raw.rep {
            ValueRep::Unboxed(t) => Some(t.clone()),
            ValueRep::Boxed => raw.ty.clone(),
        };
        let Some(ty) = observed else {
            return;
        };
        let key = (effect.to_owned(), op.to_owned());
        match self.op_args.get_mut(&key) {
            None => {
                self.op_args.insert(key, Some(ty));
            }
            Some(slot) if slot.as_ref() != Some(&ty) => {
                *slot = None;
            }
            Some(_) => {}
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "walks every SpecExprKind variant to collect unhandled effect operations and call edges"
    )]
    fn scan(&mut self, expr: &SpecExpr) {
        match &expr.kind {
            SpecExprKind::Perform { effect, op, .. } => {
                let key = (effect.clone(), op.clone());
                if !self.covered.contains(&key) && !self.direct_host.contains(effect) {
                    self.direct_ops.insert(key);
                }
            }
            SpecExprKind::CallDirect { target, .. } => {
                self.edges.push((target.clone(), self.covered.clone()));
            }
            SpecExprKind::Handle(h) => {
                let mut added = Vec::new();
                for eff in &h.effects {
                    for op in &eff.operations {
                        let key = (eff.effect.clone(), op.name.clone());
                        if self.covered.insert(key.clone()) {
                            added.push(key);
                        }
                    }
                }
                self.scan(&h.body);
                for k in added {
                    self.covered.remove(&k);
                }
                if let Some(r) = &h.ret {
                    self.scan(r);
                }
                for eff in &h.effects {
                    for op in &eff.operations {
                        self.scan(&op.function);
                    }
                }
                for arm in &h.errors {
                    self.scan(&arm.body);
                }
            }
            SpecExprKind::App { func, arg, .. } => {
                if let SpecExprKind::Perform { effect, op, .. } = &strip_perform_head(func).kind {
                    self.record_perform_arg(effect, op, arg);
                }
                self.scan(func);
                self.scan(arg);
            }
            SpecExprKind::Binary(_, func, arg) | SpecExprKind::RecordOverlay(func, arg) => {
                self.scan(func);
                self.scan(arg);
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
            | SpecExprKind::FieldByLabel { record: e, .. } => self.scan(e),
            SpecExprKind::If(c, t, e) => {
                self.scan(c);
                self.scan(t);
                self.scan(e);
            }
            SpecExprKind::Block(stmts, tail) => {
                for s in stmts {
                    self.scan(stmt_value(s));
                }
                self.scan(tail);
            }
            SpecExprKind::Match(scrut, arms) => {
                self.scan(scrut);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.scan(g);
                    }
                    self.scan(&arm.body);
                }
            }
            SpecExprKind::Loop { condition, body } => {
                self.scan(condition);
                self.scan(body);
            }
            SpecExprKind::ControlLoop {
                condition, body, ..
            } => {
                if let Some(c) = condition {
                    self.scan(c);
                }
                self.scan(body);
            }
            SpecExprKind::LoopExit { value: Some(v), .. } => self.scan(v),
            SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
                for e in es {
                    self.scan(e);
                }
            }
            SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
                for (_, e) in fields {
                    self.scan(e);
                }
            }
            SpecExprKind::Storage(_, args, _) => {
                for a in args {
                    self.scan(a);
                }
            }
            _ => {}
        }
    }
}

fn strip_perform_head(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _)
            | SpecExprKind::Dicts(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}

impl CpsPlan {
    fn susp(&self, expr: &SpecExpr, cov: &BTreeSet<EffectOp>) -> bool {
        match &expr.kind {
            SpecExprKind::Perform { effect, op, .. } => {
                !cov.contains(&(effect.clone(), op.clone()))
                    && !self.direct_host_services.contains(effect)
            }
            SpecExprKind::CallDirect { target, .. } => self
                .fn_effects
                .get(target)
                .is_some_and(|ops| ops.iter().any(|op| !cov.contains(op))),
            SpecExprKind::Handle(h) => {
                let mut next = cov.clone();
                for eff in &h.effects {
                    for op in &eff.operations {
                        next.insert((eff.effect.clone(), op.name.clone()));
                    }
                }
                self.susp(&h.body, &next)
                    || h.ret.as_ref().is_some_and(|r| self.susp(r, cov))
                    || h.effects
                        .iter()
                        .any(|eff| eff.operations.iter().any(|op| self.susp(&op.function, cov)))
                    || h.errors.iter().any(|a| self.susp(&a.body, cov))
            }
            SpecExprKind::App { func, arg, .. }
            | SpecExprKind::Binary(_, func, arg)
            | SpecExprKind::RecordOverlay(func, arg) => self.susp(func, cov) || self.susp(arg, cov),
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
            | SpecExprKind::FieldByLabel { record: e, .. } => self.susp(e, cov),
            SpecExprKind::If(c, t, e) => {
                self.susp(c, cov) || self.susp(t, cov) || self.susp(e, cov)
            }
            SpecExprKind::Block(stmts, tail) => {
                stmts.iter().any(|s| self.susp(stmt_value(s), cov)) || self.susp(tail, cov)
            }
            SpecExprKind::Match(scrut, arms) => {
                self.susp(scrut, cov)
                    || arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(|g| self.susp(g, cov))
                            || self.susp(&a.body, cov)
                    })
            }
            SpecExprKind::Loop { condition, body } => {
                self.susp(condition, cov) || self.susp(body, cov)
            }
            SpecExprKind::ControlLoop {
                condition, body, ..
            } => condition.as_ref().is_some_and(|c| self.susp(c, cov)) || self.susp(body, cov),
            SpecExprKind::LoopExit { value: Some(v), .. } => self.susp(v, cov),
            SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
                es.iter().any(|e| self.susp(e, cov))
            }
            SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
                fields.iter().any(|(_, e)| self.susp(e, cov))
            }
            SpecExprKind::Storage(_, args, _) => args.iter().any(|a| self.susp(a, cov)),
            _ => false,
        }
    }

    fn has_cps(&self, expr: &SpecExpr) -> bool {
        match &expr.kind {
            SpecExprKind::CallDirect { target, .. } => self.may_suspend.contains(target),
            SpecExprKind::App { func, arg, .. }
            | SpecExprKind::Binary(_, func, arg)
            | SpecExprKind::RecordOverlay(func, arg) => self.has_cps(func) || self.has_cps(arg),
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
            | SpecExprKind::Dicts(e, _) => self.has_cps(e),
            SpecExprKind::If(c, t, e) => self.has_cps(c) || self.has_cps(t) || self.has_cps(e),
            SpecExprKind::Block(stmts, tail) => {
                stmts.iter().any(|s| self.has_cps(stmt_value(s))) || self.has_cps(tail)
            }
            SpecExprKind::Match(s, arms) => {
                self.has_cps(s)
                    || arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(|g| self.has_cps(g)) || self.has_cps(&a.body)
                    })
            }
            SpecExprKind::Loop { condition, body } => self.has_cps(condition) || self.has_cps(body),
            SpecExprKind::ControlLoop {
                condition, body, ..
            } => condition.as_ref().is_some_and(|c| self.has_cps(c)) || self.has_cps(body),
            SpecExprKind::LoopExit { value: Some(v), .. } => self.has_cps(v),
            SpecExprKind::Tuple(es) | SpecExprKind::List(es) => es.iter().any(|e| self.has_cps(e)),
            SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
                fields.iter().any(|(_, e)| self.has_cps(e))
            }
            SpecExprKind::Storage(_, args, _) => args.iter().any(|a| self.has_cps(a)),
            _ => false,
        }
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
