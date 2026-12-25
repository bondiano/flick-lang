//! Private aggregate destination and reusable scratch-slot analysis + scalarization (`#1678`).
//!
//! Recognizes private closed records initialized in a `let mut` slot or threaded
//! through a loop / self-tail-recursive call whose intermediate aggregate identity
//! never escapes (no closure, slice, unknown callback, or pending cleanup capture).
//! On GC targets (JS, Go), [`scalarize_private_scratch_slots`] replaces the loop
//! scratch slot with per-field scalar `Stmt::Var` locals and materializes the
//! destination record once at return.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact,
    OwnershipSite, Pat, Stmt, SubobjectPath, TypeRef,
};

use super::{
    ModuleOwnershipPlan, app_spine, expr_key, is_cleanup_or_async_global, is_slice_global,
    peel_dicts,
};

/// Approved private aggregate scratch slot or returned-destination builder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScratchSlotPlan {
    pub binding: String,
    pub fields: Vec<String>,
    pub in_loop: bool,
    pub dest_return: bool,
}

/// Scans `module` for private aggregate scratch slots / destination builders
/// and records validated [`ScratchSlotPlan`]s and [`OwnershipEvidence`] claims.
pub(crate) fn analyze_module_scratch_slots(module: &Module, plan: &mut ModuleOwnershipPlan) {
    for item in &module.items {
        let ItemKind::Value { name, body, .. } = &item.kind else {
            continue;
        };
        scan_expr_slots(name, body, plan);
    }
}

fn scan_expr_slots(item_name: &str, expr: &Expr, plan: &mut ModuleOwnershipPlan) {
    expr.walk_preorder(&mut |cur| {
        if let ExprKind::Block(stmts, tail) = &cur.kind {
            let mut block_plans = Vec::new();
            for (idx, stmt) in stmts.iter().enumerate() {
                let Stmt::Var { name, value, .. } = stmt else {
                    continue;
                };
                let ExprKind::Record(init_fields) = &value.kind else {
                    continue;
                };
                if init_fields.is_empty() {
                    continue;
                }
                let labels: Vec<String> = init_fields.iter().map(|(l, _)| l.clone()).collect();
                let label_set: BTreeSet<&str> = labels.iter().map(String::as_str).collect();
                let mut check = SlotCheck::default();
                for s in &stmts[idx + 1..] {
                    check_stmt_slot(s, name, &label_set, false, &mut check);
                }
                let dest_return = matches!(&tail.kind, ExprKind::Var(n) if n == name);
                if !dest_return {
                    check_expr_slot(tail, name, &label_set, false, &mut check);
                }
                if matches!(
                    check.disqualified,
                    Some(
                        SlotDisqualify::Captured | SlotDisqualify::Cleanup | SlotDisqualify::Sliced
                    )
                ) {
                    plan.stats.declined_scratch_slots =
                        plan.stats.declined_scratch_slots.saturating_add(1);
                    continue;
                }
                if check.disqualified.is_some() || !check.has_update {
                    continue;
                }
                plan.stats.scratch_slots = plan.stats.scratch_slots.saturating_add(1);
                if dest_return {
                    plan.stats.dest_aggregates = plan.stats.dest_aggregates.saturating_add(1);
                }
                plan.push_evidence(OwnershipEvidence {
                    version: OWNERSHIP_EVIDENCE_VERSION,
                    item: item_name.to_owned(),
                    fact: OwnershipFact::ExclusiveAllocation {
                        path: SubobjectPath::root(),
                    },
                    site: OwnershipSite::AggregateSlot {
                        binding: name.clone(),
                    },
                    required_capability: None,
                });
                block_plans.push(ScratchSlotPlan {
                    binding: name.clone(),
                    fields: labels,
                    in_loop: check.updated_in_loop,
                    dest_return,
                });
            }
            if !block_plans.is_empty() {
                plan.scratch_slots.insert(expr_key(cur), block_plans);
            }
        }
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotDisqualify {
    Captured,
    Cleanup,
    Sliced,
    Other,
}

#[derive(Default)]
struct SlotCheck {
    has_update: bool,
    updated_in_loop: bool,
    disqualified: Option<SlotDisqualify>,
}

impl SlotCheck {
    fn disqualify(&mut self, reason: SlotDisqualify) {
        if self.disqualified.is_none() || matches!(self.disqualified, Some(SlotDisqualify::Other)) {
            self.disqualified = Some(reason);
        }
    }
}

fn slot_update_fields<'a>(value: &'a Expr, var: &str) -> Option<&'a [(String, Expr)]> {
    match &value.kind {
        ExprKind::Update(base, updates) if matches!(&base.kind, ExprKind::Var(n) if n == var) => {
            Some(updates.as_slice())
        }
        ExprKind::RecordOverlay(base, right) if matches!(&base.kind, ExprKind::Var(n) if n == var) =>
        {
            let ExprKind::Record(updates) = &right.kind else {
                return None;
            };
            Some(updates.as_slice())
        }
        _ => None,
    }
}

fn check_stmt_slot(
    stmt: &Stmt,
    var: &str,
    fields: &BTreeSet<&str>,
    in_loop: bool,
    out: &mut SlotCheck,
) {
    match stmt {
        Stmt::Assign(target, value) if target == var => {
            if let Some(updates) = slot_update_fields(value, var)
                && updates.iter().all(|(f, _)| fields.contains(f.as_str()))
            {
                out.has_update = true;
                out.updated_in_loop |= in_loop;
                for (_, v) in updates {
                    check_expr_slot(v, var, fields, in_loop, out);
                }
            } else {
                out.disqualify(SlotDisqualify::Other);
            }
        }
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Expr(value) => check_expr_slot(value, var, fields, in_loop, out),
        Stmt::Fun { value, .. } => {
            if uses_binding(value, var) {
                out.disqualify(SlotDisqualify::Captured);
            }
        }
    }
}

fn uses_binding(expr: &Expr, name: &str) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        if matches!(&cur.kind, ExprKind::Local(n) | ExprKind::Var(n) if n == name) {
            return true;
        }
        if let ExprKind::Block(stmts, _) = &cur.kind
            && stmts
                .iter()
                .any(|s| matches!(s, Stmt::Assign(n, _) if n == name))
        {
            return true;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    false
}

fn check_expr_slot(
    expr: &Expr,
    var: &str,
    fields: &BTreeSet<&str>,
    in_loop: bool,
    out: &mut SlotCheck,
) {
    let mut stack = vec![(expr, in_loop)];
    while let Some((cur, in_loop)) = stack.pop() {
        match &cur.kind {
            ExprKind::Field(base, field) if matches!(&base.kind, ExprKind::Var(n) if n == var) => {
                if !fields.contains(field.label.as_str()) {
                    out.disqualify(SlotDisqualify::Other);
                }
            }
            ExprKind::Var(n) | ExprKind::Local(n) if n == var => {
                out.disqualify(SlotDisqualify::Other);
            }
            ExprKind::Lambda { body, .. }
            | ExprKind::Task(body)
            | ExprKind::Generate { body, .. } => {
                if uses_binding(body, var) {
                    out.disqualify(SlotDisqualify::Captured);
                }
            }
            ExprKind::Loop { condition, body } => {
                stack.push((body, true));
                stack.push((condition, true));
            }
            ExprKind::ControlLoop {
                condition, body, ..
            } => {
                stack.push((body, true));
                if let Some(c) = condition {
                    stack.push((c, true));
                }
            }
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    check_stmt_slot(s, var, fields, in_loop, out);
                }
                stack.push((tail, in_loop));
            }
            ExprKind::App { .. } => {
                let (head, args) = app_spine(cur);
                let head = peel_dicts(head);
                if let ExprKind::Global { module, name, .. } = &head.kind {
                    if is_cleanup_or_async_global(module, name) && uses_binding(cur, var) {
                        out.disqualify(SlotDisqualify::Cleanup);
                        continue;
                    }
                    if is_slice_global(module, name) && uses_binding(cur, var) {
                        out.disqualify(SlotDisqualify::Sliced);
                        continue;
                    }
                }
                for (arg, _) in args.into_iter().rev() {
                    stack.push((arg, in_loop));
                }
                stack.push((head, in_loop));
            }
            _ => cur.each_child(&mut |c| stack.push((c, in_loop))),
        }
    }
}

/// Scalarizes eligible private aggregate `let mut` scratch slots into per-field
/// scalar `Stmt::Var` locals, materializing the destination record only once on
/// return. Preserves exact source evaluation order and exception safety by
/// evaluating all update RHS expressions into temporaries before mutating fields.
/// Returns the number of scratch slots scalarized.
pub fn scalarize_private_scratch_slots(module: &mut Module) -> usize {
    let mut fresh = 0usize;
    let mut count = 0usize;
    for item in &mut module.items {
        if !item.allows_optimization() {
            continue;
        }
        match &mut item.kind {
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                count += scalarize_expr(body, &mut fresh);
            }
            ItemKind::Instance { methods, .. } => {
                for (_, body) in methods {
                    count += scalarize_expr(body, &mut fresh);
                }
            }
            _ => {}
        }
    }
    count
}

fn scalarize_expr(expr: &mut Expr, fresh: &mut usize) -> usize {
    let mut count = 0usize;
    expr.walk_preorder_mut(&mut |cur| {
        if let ExprKind::Block(stmts, tail) = &mut cur.kind {
            count += scalarize_block(stmts, tail, fresh);
        }
    });
    count
}

fn scalarize_block(stmts: &mut Vec<Stmt>, tail: &mut Expr, fresh: &mut usize) -> usize {
    let mut count = 0usize;
    let mut idx = 0usize;
    while idx < stmts.len() {
        let candidate = match &stmts[idx] {
            Stmt::Var {
                name,
                ty,
                value:
                    Expr {
                        kind: ExprKind::Record(init_fields),
                        span,
                        ty: rec_ty,
                    },
            } if !init_fields.is_empty() => {
                let labels: Vec<String> = init_fields.iter().map(|(l, _)| l.clone()).collect();
                let label_set: BTreeSet<&str> = labels.iter().map(String::as_str).collect();
                let mut check = SlotCheck::default();
                for s in &stmts[idx + 1..] {
                    check_stmt_slot(s, name, &label_set, false, &mut check);
                }
                let dest_return = matches!(&tail.kind, ExprKind::Var(n) if n == name);
                if !dest_return {
                    check_expr_slot(tail, name, &label_set, false, &mut check);
                }
                if check.disqualified.is_none() && check.has_update {
                    Some((
                        name.clone(),
                        ty.clone().or_else(|| rec_ty.clone()),
                        *span,
                        labels,
                        dest_return,
                    ))
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some((var_name, record_ty, span, labels, dest_return)) = candidate else {
            idx += 1;
            continue;
        };
        let Stmt::Var {
            value: init_expr, ..
        } = stmts.remove(idx)
        else {
            unreachable!();
        };
        let ExprKind::Record(init_fields) = init_expr.into_kind() else {
            unreachable!();
        };
        let mut slot_names: BTreeMap<String, (String, Option<TypeRef>)> = BTreeMap::new();
        let mut init_vars = Vec::with_capacity(init_fields.len());
        for (label, val) in init_fields {
            let slot_var = format!("{var_name}$slot_{label}");
            let field_ty = val.ty.clone();
            slot_names.insert(label, (slot_var.clone(), field_ty.clone()));
            init_vars.push(Stmt::Var {
                name: slot_var,
                ty: field_ty,
                value: val,
            });
        }
        let inserted = init_vars.len();
        let mut tail_stmts: Vec<Stmt> = stmts.drain(idx..).collect();
        let mut rewritten = Vec::with_capacity(tail_stmts.len());
        for stmt in tail_stmts.drain(..) {
            rewrite_stmt(stmt, &var_name, &slot_names, fresh, &mut rewritten);
        }
        stmts.splice(idx..idx, init_vars);
        stmts.extend(rewritten);
        if dest_return {
            let fields = labels
                .iter()
                .map(|l| {
                    let (slot_var, fty) = &slot_names[l];
                    (
                        l.clone(),
                        Expr::with_ty(ExprKind::Var(slot_var.clone()), span, fty.clone()),
                    )
                })
                .collect();
            *tail = Expr::with_ty(ExprKind::Record(fields), tail.span, record_ty);
        } else {
            rewrite_expr(tail, &var_name, &slot_names, fresh);
        }
        idx += inserted;
        count += 1;
    }
    count
}

fn rewrite_stmt(
    stmt: Stmt,
    var: &str,
    slots: &BTreeMap<String, (String, Option<TypeRef>)>,
    fresh: &mut usize,
    out: &mut Vec<Stmt>,
) {
    match stmt {
        Stmt::Assign(target, value) if target == var => {
            let updates = match value.into_kind() {
                ExprKind::Update(_, updates) => updates,
                ExprKind::RecordOverlay(_, right) => match right.into_kind() {
                    ExprKind::Record(updates) => updates,
                    _ => unreachable!("checked by SlotCheck"),
                },
                _ => unreachable!("checked by SlotCheck"),
            };
            let mut temps = Vec::with_capacity(updates.len());
            for (label, mut rhs) in updates {
                rewrite_expr(&mut rhs, var, slots, fresh);
                let tmp = format!("$slot_tmp_{}", *fresh);
                *fresh += 1;
                let ty = rhs.ty.clone();
                let bt = ty.clone().map_or_default(|t| vec![(tmp.clone(), t)]);
                let span = rhs.span;
                out.push(Stmt::let_typed(Pat::Bind(tmp.clone()), bt, rhs));
                temps.push((label, tmp, span, ty));
            }
            for (label, tmp, span, ty) in temps {
                let (slot_var, _) = &slots[&label];
                out.push(Stmt::Assign(
                    slot_var.clone(),
                    Expr::with_ty(ExprKind::Local(tmp), span, ty),
                ));
            }
        }
        Stmt::Let {
            pat,
            binder_types,
            mut value,
        } => {
            rewrite_expr(&mut value, var, slots, fresh);
            out.push(Stmt::Let {
                pat,
                binder_types,
                value,
            });
        }
        Stmt::Var {
            name,
            ty,
            mut value,
        } => {
            rewrite_expr(&mut value, var, slots, fresh);
            out.push(Stmt::Var { name, ty, value });
        }
        Stmt::Assign(target, mut value) => {
            rewrite_expr(&mut value, var, slots, fresh);
            out.push(Stmt::Assign(target, value));
        }
        Stmt::Expr(mut e) => {
            rewrite_expr(&mut e, var, slots, fresh);
            out.push(Stmt::Expr(e));
        }
        Stmt::Fun { .. } => out.push(stmt),
    }
}

fn rewrite_expr(
    expr: &mut Expr,
    var: &str,
    slots: &BTreeMap<String, (String, Option<TypeRef>)>,
    fresh: &mut usize,
) {
    if let ExprKind::Field(base, field) = &expr.kind
        && matches!(&base.kind, ExprKind::Var(n) if n == var)
        && let Some((slot_var, fty)) = slots.get(&field.label)
    {
        expr.kind = ExprKind::Var(slot_var.clone());
        if expr.ty.is_none() {
            expr.ty = fty.clone();
        }
        return;
    }
    match &mut expr.kind {
        ExprKind::Block(stmts, tail) => {
            let old = mem::take(stmts);
            let mut next = Vec::with_capacity(old.len());
            for s in old {
                rewrite_stmt(s, var, slots, fresh, &mut next);
            }
            *stmts = next;
            rewrite_expr(tail, var, slots, fresh);
        }
        ExprKind::If(c, t, e) => {
            rewrite_expr(c, var, slots, fresh);
            rewrite_expr(t, var, slots, fresh);
            rewrite_expr(e, var, slots, fresh);
        }
        ExprKind::Loop { condition, body } => {
            rewrite_expr(condition, var, slots, fresh);
            rewrite_expr(body, var, slots, fresh);
        }
        ExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                rewrite_expr(c, var, slots, fresh);
            }
            rewrite_expr(body, var, slots, fresh);
        }
        ExprKind::Match(scrut, arms) => {
            rewrite_expr(scrut, var, slots, fresh);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    rewrite_expr(g, var, slots, fresh);
                }
                rewrite_expr(&mut arm.body, var, slots, fresh);
            }
        }
        ExprKind::App { func, arg, .. }
        | ExprKind::Binary(_, func, arg)
        | ExprKind::RecordOverlay(func, arg)
        | ExprKind::WithOwnerEvidence(func, arg) => {
            rewrite_expr(func, var, slots, fresh);
            rewrite_expr(arg, var, slots, fresh);
        }
        ExprKind::Tuple(items) | ExprKind::List(items) => {
            for item in items {
                rewrite_expr(item, var, slots, fresh);
            }
        }
        ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
            for (_, v) in fields {
                rewrite_expr(v, var, slots, fresh);
            }
        }
        ExprKind::Update(base, fields) => {
            rewrite_expr(base, var, slots, fresh);
            for (_, v) in fields {
                rewrite_expr(v, var, slots, fresh);
            }
        }
        ExprKind::Field(base, _)
        | ExprKind::Ignore(base)
        | ExprKind::Await(base)
        | ExprKind::Not(base)
        | ExprKind::Neg(_, base)
        | ExprKind::Unwrap(base)
        | ExprKind::Yield(base)
        | ExprKind::Lift(base, _)
        | ExprKind::Dicts(base, _)
        | ExprKind::Within(_, base)
        | ExprKind::Abstract(_, base) => rewrite_expr(base, var, slots, fresh),
        ExprKind::Storage(s) => {
            for op in &mut s.operands {
                rewrite_expr(op, var, slots, fresh);
            }
        }
        ExprKind::LoopExit { value: Some(v), .. } => {
            rewrite_expr(v, var, slots, fresh);
        }
        _ => {}
    }
}
