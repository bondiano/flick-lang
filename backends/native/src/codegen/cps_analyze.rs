//! Selective suspension classification and deterministic effect/op ID hashing (`#2532`).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecHandler, SpecStmt, SpecializedProgram, SymbolId, ValueRep,
};
use flick_ir::TypeRef;
use flick_ir::memory::{SuspensionClass, TypedMemoryProgram};

use super::dyn_analyze::{peel_sync_lambda, stmt_value, strip_perform_head};
use super::pattern::collect_inline_handlers;

/// `(effect_name, op_name)` key identifying a single algebraic effect operation.
pub type EffectOp = (String, String);

/// Module-wide selective CPS classification plan.
#[derive(Debug, Default)]
pub struct CpsPlan {
    /// Exact unhandled `(effect, op)` pairs reachable from each function (CPS-only).
    pub fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>>,
    /// All unhandled `(effect, op)` pairs reachable from each function (including dynamic POSIX).
    pub raw_fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>>,
    /// Functions that may suspend via at least one unhandled/non-inlineable CPS effect.
    pub may_suspend: BTreeSet<SymbolId>,
    /// Built-in POSIX host services lowered directly without selective CPS frames.
    pub direct_host_services: BTreeSet<String>,
    /// Whether POSIX dynamic stack handles `Tail`/`Abort`/`ControlTailOrAbort` effects.
    pub dynamic_posix: bool,
    /// Effects handled dynamically on POSIX (excluding `control_effects`).
    pub dyn_effects: BTreeSet<String>,
    /// Effects with at least one general (non-tail-or-abort) `OpClass::Control` handler.
    pub control_effects: BTreeSet<String>,
    /// Consistent unboxed argument type observed at `Perform` sites per `(effect, op)`.
    pub op_arg_types: BTreeMap<EffectOp, Option<TypeRef>>,
    /// Suspension summary imported from `#2529` `TypedMemoryProgram::suspension_sites` when present.
    pub memory_ir_may_suspend_count: usize,
    /// Whether the POSIX program spawns/cancels fibers or runs `timeout*`, needing loop interrupt polls.
    pub has_async_cancel: bool,
}

impl CpsPlan {
    /// Classifies every function in `specialized` by fixed-point reachability over
    /// genuine suspension sites (excluding closed pure scalar tail-resume handlers).
    #[must_use]
    pub fn build(
        specialized: &SpecializedProgram,
        typed_memory: Option<&TypedMemoryProgram>,
    ) -> Self {
        Self::build_for_target(specialized, typed_memory, BTreeSet::new(), false)
    }

    /// Classifies every function with direct synchronous host services.
    #[must_use]
    pub fn build_for_profile(
        specialized: &SpecializedProgram,
        typed_memory: Option<&TypedMemoryProgram>,
        direct_host_services: BTreeSet<String>,
    ) -> Self {
        Self::build_for_target(specialized, typed_memory, direct_host_services, false)
    }

    /// Classifies every function; with `dynamic_posix`, only non-tail-or-abort `Control` enters CPS.
    #[must_use]
    pub fn build_for_target(
        specialized: &SpecializedProgram,
        typed_memory: Option<&TypedMemoryProgram>,
        direct_host_services: BTreeSet<String>,
        dynamic_posix: bool,
    ) -> Self {
        let count = typed_memory.map_or(0, |tm| {
            tm.suspension_sites
                .values()
                .filter(|s| s.class == SuspensionClass::MaySuspend)
                .count()
        });
        Self::build_for_target_with_count(specialized, count, direct_host_services, dynamic_posix)
    }

    /// Classifies every function using a pre-extracted suspension count.
    #[must_use]
    pub fn build_for_target_with_count(
        specialized: &SpecializedProgram,
        memory_ir_may_suspend_count: usize,
        direct_host_services: BTreeSet<String>,
        dynamic_posix: bool,
    ) -> Self {
        let mut dyn_effects = BTreeSet::new();
        let mut control_effects = BTreeSet::new();
        if dynamic_posix {
            for &svc in super::dyn_analyze::BUILTIN_DYN_SERVICES {
                dyn_effects.insert(svc.to_owned());
            }
            for def in specialized.definitions.values() {
                super::dyn_analyze::collect_dyn_and_control_effects(
                    &def.body,
                    &mut dyn_effects,
                    &mut control_effects,
                );
            }
            for ctrl in &control_effects {
                dyn_effects.remove(ctrl);
            }
        }

        let mut fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>> = BTreeMap::new();
        let mut raw_fn_effects: BTreeMap<SymbolId, BTreeSet<EffectOp>> = BTreeMap::new();
        let mut call_edges: BTreeMap<SymbolId, Vec<(SymbolId, BTreeSet<EffectOp>)>> =
            BTreeMap::new();
        let mut op_arg_types: BTreeMap<EffectOp, Option<TypeRef>> = BTreeMap::new();

        let mut has_async_cancel = false;
        for (sym, def) in &specialized.definitions {
            let body = match &def.body.kind {
                SpecExprKind::Lambda { body, .. } => body.as_ref(),
                _ => &def.body,
            };
            let mut ctx = ScanCtx {
                direct_host: &direct_host_services,
                dyn_effects: &dyn_effects,
                covered: BTreeSet::new(),
                direct_ops: BTreeSet::new(),
                raw_ops: BTreeSet::new(),
                edges: Vec::new(),
                op_args: &mut op_arg_types,
                has_async_cancel: false,
            };
            ctx.scan(body);
            if ctx.has_async_cancel {
                has_async_cancel = true;
            }
            fn_effects.insert(sym.clone(), ctx.direct_ops);
            raw_fn_effects.insert(sym.clone(), ctx.raw_ops);
            call_edges.insert(sym.clone(), ctx.edges);
        }

        super::dyn_analyze::propagate_effects(&mut fn_effects, &call_edges);
        super::dyn_analyze::propagate_effects(&mut raw_fn_effects, &call_edges);

        let may_suspend: BTreeSet<SymbolId> = fn_effects
            .iter()
            .filter(|(_, ops)| !ops.is_empty())
            .map(|(sym, _)| sym.clone())
            .collect();

        Self {
            fn_effects,
            raw_fn_effects,
            may_suspend,
            direct_host_services,
            dynamic_posix,
            dyn_effects,
            control_effects,
            op_arg_types,
            memory_ir_may_suspend_count,
            has_async_cancel: dynamic_posix && has_async_cancel,
        }
    }

    /// Returns `true` if `effect` uses the POSIX dynamic stack instead of selective CPS.
    #[must_use]
    pub fn is_dyn_effect(&self, effect: &str) -> bool {
        self.dynamic_posix && self.dyn_effects.contains(effect)
    }

    /// Returns `true` if `sym` has any unhandled effect (CPS or dynamic POSIX).
    #[must_use]
    pub fn fn_has_any_effect(&self, sym: &SymbolId) -> bool {
        self.raw_fn_effects
            .get(sym)
            .is_some_and(|ops| !ops.is_empty())
    }

    /// Returns `true` if `sym` may suspend and requires a selective-CPS step entry.
    #[must_use]
    pub fn fn_may_suspend(&self, sym: &SymbolId) -> bool {
        self.may_suspend.contains(sym)
    }

    /// Returns `true` if `expr` may call a function/closure reaching an effect dynamically.
    #[must_use]
    pub fn expr_calls_effectful_fn(&self, expr: &SpecExpr, covered: &BTreeSet<EffectOp>) -> bool {
        super::dyn_analyze::expr_may_call_dynamic_effect(
            expr,
            &self.raw_fn_effects,
            covered,
            &self.direct_host_services,
        )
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
        super::dyn_handle_arms::expr_calls_cps_fn(expr, &self.may_suspend)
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

pub use super::dyn_analyze::effect_op_ids;

/// Checks if a `Handle` qualifies for zero-allocation closed pure scalar inline lowering.
#[must_use]
pub fn handler_is_inline_pure(handler: &SpecHandler, span: flick_ir::Span) -> bool {
    handler.ret.is_none()
        && handler.errors.is_empty()
        && collect_inline_handlers(&handler.effects, span).is_ok()
}

struct ScanCtx<'a> {
    direct_host: &'a BTreeSet<String>,
    dyn_effects: &'a BTreeSet<String>,
    covered: BTreeSet<EffectOp>,
    direct_ops: BTreeSet<EffectOp>,
    raw_ops: BTreeSet<EffectOp>,
    edges: Vec<(SymbolId, BTreeSet<EffectOp>)>,
    op_args: &'a mut BTreeMap<EffectOp, Option<TypeRef>>,
    has_async_cancel: bool,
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
                    self.raw_ops.insert(key.clone());
                    if !self.dyn_effects.contains(effect) {
                        self.direct_ops.insert(key);
                    }
                }
            }
            SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
                if super::dyn_analyze::is_async_cancel_sym(target.as_str()) {
                    self.has_async_cancel = true;
                }
                self.edges.push((target.clone(), self.covered.clone()));
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                if super::dyn_analyze::is_async_cancel_foreign(module, name) {
                    self.has_async_cancel = true;
                }
                self.raw_ops.insert(("*".to_owned(), "*".to_owned()));
            }
            SpecExprKind::MethodCall { .. } => {
                self.raw_ops.insert(("*".to_owned(), "*".to_owned()));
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
                    self.scan(peel_sync_lambda(r));
                }
                for eff in &h.effects {
                    for op in &eff.operations {
                        self.scan(peel_sync_lambda(&op.function));
                    }
                }
                for arm in &h.errors {
                    if let Some(g) = &arm.guard {
                        self.scan(g);
                    }
                    self.scan(&arm.body);
                }
            }
            SpecExprKind::App { func, arg, .. } => {
                let head = strip_perform_head(func);
                if let SpecExprKind::Perform { effect, op, .. } = &head.kind {
                    self.record_perform_arg(effect, op, arg);
                } else if !super::dyn_analyze::is_direct_app_head(head) {
                    self.raw_ops.insert(("*".to_owned(), "*".to_owned()));
                }
                self.scan(func);
                self.scan(arg);
            }
            SpecExprKind::Await(e) | SpecExprKind::Task(e) => {
                self.raw_ops.insert(("*".to_owned(), "*".to_owned()));
                self.scan(e);
            }
            SpecExprKind::Binary(_, func, arg) | SpecExprKind::RecordOverlay(func, arg) => {
                self.scan(func);
                self.scan(arg);
            }
            SpecExprKind::Not(e)
            | SpecExprKind::Neg(_, e)
            | SpecExprKind::Ignore(e)
            | SpecExprKind::Unwrap(e)
            | SpecExprKind::Yield(e)
            | SpecExprKind::Lift(e, _)
            | SpecExprKind::Dicts(e, _)
            | SpecExprKind::Within(_, e)
            | SpecExprKind::Generate { body: e, .. }
            | SpecExprKind::Box { expr: e, .. }
            | SpecExprKind::Unbox { expr: e, .. }
            | SpecExprKind::FieldOffset { record: e, .. }
            | SpecExprKind::FieldByLabel { record: e, .. } => self.scan(e),
            SpecExprKind::WithOwnerEvidence(a, b) => {
                self.scan(a);
                self.scan(b);
            }
            SpecExprKind::Each {
                stop, source, body, ..
            } => {
                if let Some(s) = stop {
                    self.scan(s);
                }
                self.scan(source);
                self.scan(body);
            }
            SpecExprKind::UpdateByLabel { record, fields } => {
                self.scan(record);
                for (_, e) in fields {
                    self.scan(e);
                }
            }
            SpecExprKind::UpdateOffset { record, fields } => {
                self.scan(record);
                for (_, _, _, e) in fields {
                    self.scan(e);
                }
            }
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

impl CpsPlan {
    fn susp(&self, expr: &SpecExpr, cov: &BTreeSet<EffectOp>) -> bool {
        match &expr.kind {
            SpecExprKind::Perform { effect, op, .. } => {
                !cov.contains(&(effect.clone(), op.clone()))
                    && !self.direct_host_services.contains(effect)
                    && !self.dyn_effects.contains(effect)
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
}
