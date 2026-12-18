//! Conservative binding escape, aliasing, and liveness verification for
//! fail-closed ownership evidence validation (`#1678`).

use std::collections::{BTreeMap, BTreeSet};

use super::ownership::{
    app_spine, param_is_shared_storage, pat_binds, peel_dicts, record_update_parts,
};
use crate::{Expr, ExprKind, Pat, Retention, Stmt, StorageOp};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SafetyViolation {
    SharedStorage,
    CapturedByClosure,
    RetainedSlice,
    UnknownCallback,
    RetainingForeign,
    LiveAfterUpdate,
}

impl SafetyViolation {
    pub(super) const fn reason(self) -> &'static str {
        match self {
            Self::SharedStorage => "shared storage cannot be exclusive",
            Self::CapturedByClosure => "captured by closure or cleanup",
            Self::RetainedSlice => "aliased by retained slice",
            Self::UnknownCallback => "passed to unknown callback",
            Self::RetainingForeign => "passed to retaining foreign call",
            Self::LiveAfterUpdate => "old version remains live after update",
        }
    }
}

fn is_slice_global(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        (
            "List" | "List.Slice" | "List.Core",
            "slice" | "take" | "drop" | "take_right" | "drop_right" | "tail" | "init" | "split_at"
        ) | ("Bytes" | "Bytes.Slice" | "Chunk", "slice" | "take" | "drop")
    )
}

#[derive(Clone, Copy)]
pub(super) struct ScanCtx<'a> {
    pub(super) binding: &'a str,
    pub(super) closure_depth: usize,
    pub(super) decl_depth: Option<usize>,
    pub(super) in_sync_borrow: bool,
    pub(super) foreign_retentions: &'a BTreeMap<(&'a str, &'a str), Option<Retention>>,
}

impl ScanCtx<'_> {
    fn deeper(self) -> Self {
        Self {
            closure_depth: self.closure_depth + 1,
            in_sync_borrow: false,
            ..self
        }
    }

    fn declared_here(self) -> Self {
        Self {
            decl_depth: Some(self.closure_depth),
            ..self
        }
    }
}

pub(super) fn scan_binding_safety(
    expr: &Expr,
    ctx: ScanCtx<'_>,
    safety: &mut BTreeSet<SafetyViolation>,
) {
    let binding = ctx.binding;
    match &expr.kind {
        ExprKind::Local(name) | ExprKind::Var(name) if name == binding => {
            if param_is_shared_storage(expr.ty.as_deref()) {
                safety.insert(SafetyViolation::SharedStorage);
            }
            if ctx.decl_depth.is_some_and(|d| ctx.closure_depth > d) && !ctx.in_sync_borrow {
                safety.insert(SafetyViolation::CapturedByClosure);
            }
        }
        ExprKind::Lambda { params, body } => {
            if params.iter().any(|p| pat_binds(&p.pat, binding)) {
                for p in params {
                    if pat_binds(&p.pat, binding)
                        && param_is_shared_storage(p.binder_type(binding).map(|ty| &**ty))
                    {
                        safety.insert(SafetyViolation::SharedStorage);
                    }
                }
                let next = ScanCtx {
                    decl_depth: Some(ctx.closure_depth),
                    in_sync_borrow: false,
                    ..ctx
                };
                scan_binding_safety(body, next, safety);
            } else {
                let next = if ctx.in_sync_borrow {
                    ScanCtx {
                        in_sync_borrow: false,
                        ..ctx
                    }
                } else {
                    ctx.deeper()
                };
                scan_binding_safety(body, next, safety);
            }
        }
        ExprKind::Task(inner) | ExprKind::Generate { body: inner, .. } => {
            scan_binding_safety(inner, ctx.deeper(), safety);
        }
        ExprKind::Storage(storage) => {
            if let StorageOp::Borrow { .. } = &storage.op
                && let [receiver, callback] = storage.operands.as_slice()
            {
                scan_binding_safety(receiver, ctx, safety);
                scan_binding_safety(
                    callback,
                    ScanCtx {
                        in_sync_borrow: true,
                        ..ctx
                    },
                    safety,
                );
            } else {
                for op in &storage.operands {
                    scan_binding_safety(op, ctx, safety);
                }
            }
        }
        ExprKind::Block(stmts, tail) => scan_block_safety(stmts, tail, ctx, safety),
        ExprKind::Match(scrut, arms) => {
            scan_binding_safety(scrut, ctx, safety);
            let scrut_is_binding =
                matches!(&scrut.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == binding);
            for arm in arms {
                if scrut_is_binding
                    && let Pat::List(_, Some(rest)) = &arm.pat
                    && !matches!(rest.as_ref(), Pat::Wild)
                {
                    safety.insert(SafetyViolation::RetainedSlice);
                }
                let arm_ctx = if pat_binds(&arm.pat, binding) {
                    ctx.declared_here()
                } else {
                    ctx
                };
                if let Some(guard) = &arm.guard {
                    scan_binding_safety(guard, arm_ctx, safety);
                }
                scan_binding_safety(&arm.body, arm_ctx, safety);
            }
        }
        ExprKind::App { .. } => scan_app_safety(expr, ctx, safety),
        _ => {
            expr.each_child(&mut |child| scan_binding_safety(child, ctx, safety));
        }
    }
}

fn scan_app_safety(expr: &Expr, ctx: ScanCtx<'_>, safety: &mut BTreeSet<SafetyViolation>) {
    let binding = ctx.binding;
    let (head, args) = app_spine(expr);
    let head = peel_dicts(head);
    let passes_binding = args
        .iter()
        .any(|arg| matches!(&arg.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == binding));
    if passes_binding {
        match &head.kind {
            ExprKind::Local(_) | ExprKind::Var(_) | ExprKind::Method { .. } => {
                safety.insert(SafetyViolation::UnknownCallback);
            }
            ExprKind::Global { module, name, .. } => {
                if is_slice_global(module, name) {
                    safety.insert(SafetyViolation::RetainedSlice);
                }
                if let Some(retention) = ctx
                    .foreign_retentions
                    .get(&(module.as_str(), name.as_str()))
                    && *retention != Some(Retention::Call)
                {
                    safety.insert(SafetyViolation::RetainingForeign);
                }
            }
            _ => {}
        }
    }
    expr.each_child(&mut |child| scan_binding_safety(child, ctx, safety));
}

fn scan_block_safety(
    stmts: &[Stmt],
    tail: &Expr,
    ctx: ScanCtx<'_>,
    safety: &mut BTreeSet<SafetyViolation>,
) {
    let binding = ctx.binding;
    let mut cur_ctx = ctx;
    let mut updated_at: Option<usize> = None;
    let mut aliases: BTreeSet<&str> = BTreeSet::from([binding]);
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Stmt::Let { pat, value, .. } => {
                if is_update_of(value, binding) {
                    updated_at = Some(idx);
                }
                scan_binding_safety(value, cur_ctx, safety);
                if updated_at.is_some_and(|u| idx > u)
                    && aliases.iter().any(|a| uses_binding(value, a))
                {
                    safety.insert(SafetyViolation::LiveAfterUpdate);
                }
                if pat_binds(pat, binding) {
                    cur_ctx = cur_ctx.declared_here();
                    updated_at = None;
                    aliases = BTreeSet::from([binding]);
                } else if let Pat::Bind(alias_name) = pat {
                    update_alias(&mut aliases, alias_name.as_str(), value);
                }
            }
            Stmt::Var { name, value, .. } => {
                scan_binding_safety(value, cur_ctx, safety);
                if updated_at.is_some_and(|u| idx > u)
                    && aliases.iter().any(|a| uses_binding(value, a))
                {
                    safety.insert(SafetyViolation::LiveAfterUpdate);
                }
                if name == binding {
                    cur_ctx = cur_ctx.declared_here();
                    updated_at = None;
                    aliases = BTreeSet::from([binding]);
                } else {
                    update_alias(&mut aliases, name.as_str(), value);
                }
            }
            Stmt::Assign(name, value) => {
                scan_binding_safety(value, cur_ctx, safety);
                if updated_at.is_some()
                    && aliases.iter().any(|a| uses_binding(value, a))
                    && name != binding
                {
                    safety.insert(SafetyViolation::LiveAfterUpdate);
                }
            }
            Stmt::Fun { name, value, .. } => {
                scan_binding_safety(value, cur_ctx.deeper(), safety);
                if name == binding {
                    cur_ctx = cur_ctx.declared_here();
                    updated_at = None;
                    aliases = BTreeSet::from([binding]);
                }
            }
            Stmt::Expr(e) => {
                if is_update_of(e, binding) {
                    updated_at = Some(idx);
                }
                scan_binding_safety(e, cur_ctx, safety);
                if updated_at.is_some_and(|u| idx > u) && aliases.iter().any(|a| uses_binding(e, a))
                {
                    safety.insert(SafetyViolation::LiveAfterUpdate);
                }
            }
        }
    }
    if updated_at.is_some() && aliases.iter().any(|a| uses_binding(tail, a)) {
        safety.insert(SafetyViolation::LiveAfterUpdate);
    }
    scan_binding_safety(tail, cur_ctx, safety);
}

fn uses_binding(expr: &Expr, name: &str) -> bool {
    let mut found = matches!(&expr.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == name);
    if !found {
        expr.each_child(&mut |c| {
            if !found && uses_binding(c, name) {
                found = true;
            }
        });
    }
    found
}

fn is_update_of(expr: &Expr, binding: &str) -> bool {
    record_update_parts(expr).is_some_and(
        |(base, _)| matches!(&base.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == binding),
    )
}

fn update_alias<'a>(aliases: &mut BTreeSet<&'a str>, target: &'a str, value: &Expr) {
    if matches!(
        &value.kind,
        ExprKind::Local(n) | ExprKind::Var(n) if aliases.contains(n.as_str())
    ) {
        aliases.insert(target);
    } else {
        aliases.remove(target);
    }
}
