//! Analysis of POSIX dynamic-stack eligibility (`Tail`, `Abort`, `ControlTailOrAbort`).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecOpArm, SpecParam, SpecStmt, SymbolId,
};
use flick_ir::OpClass;

use super::cps_analyze::EffectOp;
use super::cps_handle_util::strip_coercions_expr;
use super::ownership::collect_used_locals;
use super::pattern::simple_param_name;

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

pub(super) fn propagate_effects(
    fn_effects: &mut BTreeMap<SymbolId, BTreeSet<EffectOp>>,
    call_edges: &BTreeMap<SymbolId, Vec<(SymbolId, BTreeSet<EffectOp>)>>,
) {
    let mut rev: BTreeMap<&SymbolId, Vec<(&SymbolId, &BTreeSet<EffectOp>)>> = BTreeMap::new();
    for (caller, edges) in call_edges {
        for (callee, covered) in edges {
            rev.entry(callee).or_default().push((caller, covered));
        }
    }
    let mut worklist: Vec<SymbolId> = fn_effects
        .iter()
        .filter(|(_, ops)| !ops.is_empty())
        .map(|(sym, _)| sym.clone())
        .collect();
    let mut queued: BTreeSet<SymbolId> = worklist.iter().cloned().collect();
    while let Some(callee) = worklist.pop() {
        queued.remove(&callee);
        let Some(callers) = rev.get(&callee) else {
            continue;
        };
        let Some(callee_ops) = fn_effects.get(&callee).cloned() else {
            continue;
        };
        for &(caller, covered) in callers {
            if let Some(caller_ops) = fn_effects.get_mut(caller) {
                let mut grew = false;
                for op in &callee_ops {
                    if !covered.contains(op) && caller_ops.insert(op.clone()) {
                        grew = true;
                    }
                }
                if grew && queued.insert(caller.clone()) {
                    worklist.push(caller.clone());
                }
            }
        }
    }
}

/// Built-in POSIX host services eligible for dynamic interception on POSIX.
pub(super) const BUILTIN_DYN_SERVICES: &[&str] = &[
    "Host.Console",
    "Host.Arguments",
    "Host.Environment",
    "Host.Clock",
    "Host.Random",
    "Http.Router.RouteContext",
];

/// Collects effects handled by dynamic handlers/services (`dyn_out`) and effects
/// with at least one non-tail-or-abort `OpClass::Control` arm (`ctrl_out`).
#[expect(
    clippy::too_many_lines,
    reason = "structural AST scan over SpecExprKind for dynamic and Control effect handlers"
)]
pub(super) fn collect_dyn_and_control_effects(
    expr: &SpecExpr,
    dyn_out: &mut BTreeSet<String>,
    ctrl_out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::ServiceTag(tag) => {
            dyn_out.insert(tag.clone());
        }
        SpecExprKind::Handle(h) => {
            for eff in &h.effects {
                dyn_out.insert(eff.effect.clone());
                for op in &eff.operations {
                    if !is_control_tail_or_abort(op) {
                        ctrl_out.insert(eff.effect.clone());
                    }
                    collect_dyn_and_control_effects(&op.function, dyn_out, ctrl_out);
                }
            }
            collect_dyn_and_control_effects(&h.body, dyn_out, ctrl_out);
            if let Some(r) = &h.ret {
                collect_dyn_and_control_effects(r, dyn_out, ctrl_out);
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    collect_dyn_and_control_effects(g, dyn_out, ctrl_out);
                }
                collect_dyn_and_control_effects(&arm.body, dyn_out, ctrl_out);
            }
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg)
        | SpecExprKind::WithOwnerEvidence(func, arg) => {
            collect_dyn_and_control_effects(func, dyn_out, ctrl_out);
            collect_dyn_and_control_effects(arg, dyn_out, ctrl_out);
        }
        SpecExprKind::If(c, t, e) => {
            collect_dyn_and_control_effects(c, dyn_out, ctrl_out);
            collect_dyn_and_control_effects(t, dyn_out, ctrl_out);
            collect_dyn_and_control_effects(e, dyn_out, ctrl_out);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                let v = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                collect_dyn_and_control_effects(v, dyn_out, ctrl_out);
            }
            collect_dyn_and_control_effects(tail, dyn_out, ctrl_out);
        }
        SpecExprKind::Match(s, arms) => {
            collect_dyn_and_control_effects(s, dyn_out, ctrl_out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_dyn_and_control_effects(g, dyn_out, ctrl_out);
                }
                collect_dyn_and_control_effects(&a.body, dyn_out, ctrl_out);
            }
        }
        SpecExprKind::Loop { condition, body } => {
            collect_dyn_and_control_effects(condition, dyn_out, ctrl_out);
            collect_dyn_and_control_effects(body, dyn_out, ctrl_out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_dyn_and_control_effects(c, dyn_out, ctrl_out);
            }
            collect_dyn_and_control_effects(body, dyn_out, ctrl_out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            collect_dyn_and_control_effects(v, dyn_out, ctrl_out);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                collect_dyn_and_control_effects(s, dyn_out, ctrl_out);
            }
            collect_dyn_and_control_effects(source, dyn_out, ctrl_out);
            collect_dyn_and_control_effects(body, dyn_out, ctrl_out);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Lambda { body: e, .. }
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Generate { body: e, .. } => {
            collect_dyn_and_control_effects(e, dyn_out, ctrl_out);
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                collect_dyn_and_control_effects(e, dyn_out, ctrl_out);
            }
        }
        SpecExprKind::Record { fields, .. }
        | SpecExprKind::Dictionary(fields)
        | SpecExprKind::UpdateByLabel { fields, .. } => {
            if let SpecExprKind::UpdateByLabel { record, .. } = &expr.kind {
                collect_dyn_and_control_effects(record, dyn_out, ctrl_out);
            }
            for (_, e) in fields {
                collect_dyn_and_control_effects(e, dyn_out, ctrl_out);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            collect_dyn_and_control_effects(record, dyn_out, ctrl_out);
            for (_, _, _, e) in fields {
                collect_dyn_and_control_effects(e, dyn_out, ctrl_out);
            }
        }
        _ => {}
    }
}

pub(super) fn peel_sync_lambda(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _)
            | SpecExprKind::Abstract(_, inner)
            | SpecExprKind::Lambda { body: inner, .. } => expr = inner,
            _ => return expr,
        }
    }
}

pub(super) fn strip_perform_head(mut expr: &SpecExpr) -> &SpecExpr {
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

pub(super) fn stmt_value(stmt: &SpecStmt) -> &SpecExpr {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => value,
    }
}

pub(super) fn is_direct_app_head(head: &SpecExpr) -> bool {
    matches!(
        &head.kind,
        SpecExprKind::CallDirect { .. }
            | SpecExprKind::CallFallback { .. }
            | SpecExprKind::Construct { .. }
            | SpecExprKind::Perform { .. }
            | SpecExprKind::CallForeign { .. }
            | SpecExprKind::App { .. }
    )
}

/// Returns `true` if `expr` calls a function with unhandled effects or performs
/// an indirect closure / `Await` / foreign callback call / uncovered effect that
/// may reach an effect outside lexical inline-handler scope.
pub(super) fn expr_may_call_dynamic_effect(
    expr: &SpecExpr,
    raw_fn_effects: &BTreeMap<SymbolId, BTreeSet<EffectOp>>,
    covered: &BTreeSet<EffectOp>,
    direct_host: &BTreeSet<String>,
) -> bool {
    let rec = |e: &SpecExpr| expr_may_call_dynamic_effect(e, raw_fn_effects, covered, direct_host);
    match &expr.kind {
        SpecExprKind::Perform { effect, op, .. } => {
            !covered.contains(&(effect.clone(), op.clone())) && !direct_host.contains(effect)
        }
        SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
            raw_fn_effects
                .get(target)
                .is_some_and(|ops| !ops.is_empty())
        }
        SpecExprKind::Await(_)
        | SpecExprKind::Task(_)
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::CallForeign { .. } => true,
        SpecExprKind::App { func, arg, .. } => {
            let head = strip_coercions_expr(func);
            !is_direct_app_head(head) || rec(func) || rec(arg)
        }
        SpecExprKind::Handle(h) => {
            let mut next = covered.clone();
            for ef in &h.effects {
                for op in &ef.operations {
                    next.insert((ef.effect.clone(), op.name.clone()));
                }
            }
            expr_may_call_dynamic_effect(&h.body, raw_fn_effects, &next, direct_host)
                || h.ret.as_ref().is_some_and(rec)
                || h.effects
                    .iter()
                    .any(|ef| ef.operations.iter().any(|op| rec(&op.function)))
                || h.errors
                    .iter()
                    .any(|a| a.guard.as_ref().is_some_and(rec) || rec(&a.body))
        }
        SpecExprKind::Binary(_, a, b)
        | SpecExprKind::RecordOverlay(a, b)
        | SpecExprKind::WithOwnerEvidence(a, b) => rec(a) || rec(b),
        SpecExprKind::Each {
            stop, source, body, ..
        } => stop.as_deref().is_some_and(rec) || rec(source) || rec(body),
        SpecExprKind::UpdateByLabel { record, fields } => {
            rec(record) || fields.iter().any(|(_, e)| rec(e))
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            rec(record) || fields.iter().any(|(_, _, _, e)| rec(e))
        }
        SpecExprKind::If(c, t, e) => rec(c) || rec(t) || rec(e),
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| {
                let v = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                rec(v)
            }) || rec(tail)
        }
        SpecExprKind::Match(s, arms) => {
            rec(s)
                || arms
                    .iter()
                    .any(|a| a.guard.as_ref().is_some_and(rec) || rec(&a.body))
        }
        SpecExprKind::Loop { condition, body } => rec(condition) || rec(body),
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => condition.as_deref().is_some_and(rec) || rec(body),
        SpecExprKind::LoopExit { value: Some(v), .. } => rec(v),
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => rec(e),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            es.iter().any(rec)
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, e)| rec(e))
        }
        _ => false,
    }
}

/// Returns `true` when `op_arm` is `OpClass::Control` and every reference to its
/// `resume` parameter is a direct tail invocation (or `resume` is never referenced).
#[must_use]
pub(super) fn is_control_tail_or_abort(op_arm: &SpecOpArm) -> bool {
    if op_arm.class != OpClass::Control {
        return true;
    }
    let (_, params, body) = peel_arm_function(&op_arm.function);
    let Some(resume_param) = params.last() else {
        return true;
    };
    let resume_name = simple_param_name(&resume_param.pat, params.len() - 1);
    expr_resume_only_tail(body, &resume_name)
}

pub(super) fn peel_arm_function(expr: &SpecExpr) -> (Vec<String>, &[SpecParam], &SpecExpr) {
    let mut cur = strip_coercions_expr(expr);
    let mut dict_names = Vec::new();
    while let SpecExprKind::Abstract(names, inner) = &cur.kind {
        dict_names.extend(names.iter().cloned());
        cur = strip_coercions_expr(inner);
    }
    if let SpecExprKind::Lambda { params, body } = &cur.kind {
        (dict_names, params.as_slice(), body.as_ref())
    } else {
        (dict_names, &[], cur)
    }
}

pub(super) fn is_direct_resume_app<'a>(expr: &'a SpecExpr, resume: &str) -> Option<&'a SpecExpr> {
    let raw = strip_coercions_expr(expr);
    if let SpecExprKind::App { func, arg, .. } = &raw.kind
        && matches!(&strip_coercions_expr(func).kind, SpecExprKind::Local(n) if n == resume)
    {
        return Some(arg.as_ref());
    }
    None
}

pub(super) fn is_async_cancel_sym(sym: &str) -> bool {
    let base = sym.split('$').next().unwrap_or(sym);
    base.starts_with("Fiber.spawn")
        || base.starts_with("Fiber.interrupt")
        || base.starts_with("FiberSet.")
        || base.starts_with("FiberHandle.")
        || base.starts_with("FiberMap.")
        || base.contains("timeout")
        || base.contains("parallel")
        || base.contains("race_")
}

pub(super) fn is_async_cancel_foreign(module: &str, name: &str) -> bool {
    matches!(module, "Fiber" | "FiberSet" | "FiberHandle" | "FiberMap")
        || name.contains("timeout")
        || name.contains("parallel")
        || name.contains("race")
        || name == "spawn"
        || name == "interrupt"
}

fn expr_mentions_local(expr: &SpecExpr, name: &str) -> bool {
    let mut used = BTreeSet::new();
    collect_used_locals(expr, &BTreeMap::new(), &mut used);
    used.contains(name)
}

fn stmt_mentions_local(stmt: &SpecStmt, name: &str) -> bool {
    let val = match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => value,
    };
    expr_mentions_local(val, name)
}

fn expr_resume_only_tail(expr: &SpecExpr, resume: &str) -> bool {
    let raw = strip_coercions_expr(expr);
    if let Some(arg) = is_direct_resume_app(raw, resume) {
        return !expr_mentions_local(arg, resume);
    }
    match &raw.kind {
        SpecExprKind::If(c, t, e) => {
            !expr_mentions_local(c, resume)
                && expr_resume_only_tail(t, resume)
                && expr_resume_only_tail(e, resume)
        }
        SpecExprKind::Block(stmts, tail) => {
            !stmts.iter().any(|s| stmt_mentions_local(s, resume))
                && expr_resume_only_tail(tail, resume)
        }
        SpecExprKind::Match(scrut, arms) => {
            !expr_mentions_local(scrut, resume)
                && arms.iter().all(|a| {
                    a.guard
                        .as_ref()
                        .is_none_or(|g| !expr_mentions_local(g, resume))
                        && expr_resume_only_tail(&a.body, resume)
                })
        }
        _ => !expr_mentions_local(raw, resume),
    }
}
