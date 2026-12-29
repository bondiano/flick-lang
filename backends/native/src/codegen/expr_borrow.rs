//! Static ownership-move and strictly read-only tail-parameter analyses for
//! Perceus uniqueness preservation (`SetVar`, record updates, and `MustTail` walks).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SymbolId,
};
use flick_ir::{BinOp, Program};

use super::kernel_list::strip_wrappers;
use super::pattern::collect_pat_binders;
use super::tail_trampoline::FnSig;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// Counts unconditional occurrences of `SpecExprKind::Var(var_name)` in `expr`.
/// Returns `None` if `var_name` appears inside any conditional branch, loop,
/// lambda, or short-circuit operand (so moving out of the slot would be unsound).
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind walk counting unconditional MutVar reads"
)]
pub(super) fn count_uncond_var_uses(expr: &SpecExpr, var_name: &str) -> Option<usize> {
    match &expr.kind {
        SpecExprKind::Var(name) => Some(usize::from(name == var_name)),
        SpecExprKind::Lit(_)
        | SpecExprKind::Local(_)
        | SpecExprKind::ServiceTag(_)
        | SpecExprKind::Label(_)
        | SpecExprKind::Construct { .. }
        | SpecExprKind::CallDirect { .. }
        | SpecExprKind::CallFallback { .. }
        | SpecExprKind::CallForeign { .. }
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::Perform { .. }
        | SpecExprKind::ReadOwnerEvidence => Some(0),
        SpecExprKind::App { func, arg, .. } => {
            Some(count_uncond_var_uses(func, var_name)? + count_uncond_var_uses(arg, var_name)?)
        }
        SpecExprKind::Binary(BinOp::And | BinOp::Or, l, r) => {
            if mentions_var(r, var_name) {
                return None;
            }
            count_uncond_var_uses(l, var_name)
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            Some(count_uncond_var_uses(l, var_name)? + count_uncond_var_uses(r, var_name)?)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e) => count_uncond_var_uses(e, var_name),
        SpecExprKind::Tuple(xs) | SpecExprKind::List(xs) => {
            let mut n = 0;
            for x in xs {
                n += count_uncond_var_uses(x, var_name)?;
            }
            Some(n)
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            let mut n = 0;
            for (_, x) in fields {
                n += count_uncond_var_uses(x, var_name)?;
            }
            Some(n)
        }
        SpecExprKind::Storage(_, args, _) => {
            let mut n = 0;
            for a in args {
                n += count_uncond_var_uses(a, var_name)?;
            }
            Some(n)
        }
        SpecExprKind::Lambda { body, .. }
        | SpecExprKind::Abstract(_, body)
        | SpecExprKind::Task(body)
        | SpecExprKind::Generate { body, .. } => (!mentions_var(body, var_name)).then_some(0),
        SpecExprKind::If(c, t, e) => {
            if mentions_var(t, var_name) || mentions_var(e, var_name) {
                return None;
            }
            count_uncond_var_uses(c, var_name)
        }
        SpecExprKind::Match(s, arms) => {
            for a in arms {
                if a.guard.as_ref().is_some_and(|g| mentions_var(g, var_name))
                    || mentions_var(&a.body, var_name)
                {
                    return None;
                }
            }
            count_uncond_var_uses(s, var_name)
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut n = 0;
            for s in stmts {
                match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => n += count_uncond_var_uses(value, var_name)?,
                    SpecStmt::Var { name, value, .. } => {
                        n += count_uncond_var_uses(value, var_name)?;
                        if name == var_name {
                            return Some(n);
                        }
                    }
                    SpecStmt::Assign(name, value) => {
                        if name == var_name {
                            return None;
                        }
                        n += count_uncond_var_uses(value, var_name)?;
                    }
                }
            }
            Some(n + count_uncond_var_uses(tail, var_name)?)
        }
        SpecExprKind::Loop { condition, body } => {
            (!mentions_var(condition, var_name) && !mentions_var(body, var_name)).then_some(0)
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if stop.as_ref().is_some_and(|s| mentions_var(s, var_name))
                || mentions_var(body, var_name)
            {
                return None;
            }
            count_uncond_var_uses(source, var_name)
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            let mut n = count_uncond_var_uses(record, var_name)?;
            for (_, _, _, e) in fields {
                n += count_uncond_var_uses(e, var_name)?;
            }
            Some(n)
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            let mut n = count_uncond_var_uses(record, var_name)?;
            for (_, e) in fields {
                n += count_uncond_var_uses(e, var_name)?;
            }
            Some(n)
        }
        SpecExprKind::LoopExit { value, .. } => value
            .as_deref()
            .map_or(Some(0), |v| count_uncond_var_uses(v, var_name)),
        SpecExprKind::Handle(_) | SpecExprKind::ControlLoop { .. } => None,
    }
}

fn mentions_var(expr: &SpecExpr, var_name: &str) -> bool {
    count_uncond_var_uses(expr, var_name) != Some(0)
}

/// Checks whether `expr` accesses `Local(base_name)` ONLY through a single
/// unconditional field projection matching `(field_label, field_idx)` (`Some(true)`),
/// does not reference `base_name` at all (`Some(false)`), or uses it elsewhere (`None`).
pub(super) fn single_record_field_use(
    expr: &SpecExpr,
    base_name: &str,
    field_label: &str,
    field_idx: usize,
) -> Option<bool> {
    let n = count_field_only_uses(expr, base_name, field_label, field_idx)?;
    match n {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

fn count_field_only_uses(
    expr: &SpecExpr,
    base_name: &str,
    field_label: &str,
    field_idx: usize,
) -> Option<usize> {
    match &expr.kind {
        SpecExprKind::FieldByLabel { record, label } if matches!(&strip_wrappers(record).kind, SpecExprKind::Local(n) if n == base_name) => {
            (label == field_label).then_some(1)
        }
        SpecExprKind::FieldOffset { record, index, .. } if matches!(&strip_wrappers(record).kind, SpecExprKind::Local(n) if n == base_name) => {
            (*index == field_idx).then_some(1)
        }
        SpecExprKind::Local(n) if n == base_name => None,
        SpecExprKind::Lit(_)
        | SpecExprKind::Local(_)
        | SpecExprKind::Var(_)
        | SpecExprKind::ServiceTag(_)
        | SpecExprKind::Label(_)
        | SpecExprKind::Construct { .. }
        | SpecExprKind::CallDirect { .. }
        | SpecExprKind::CallFallback { .. }
        | SpecExprKind::CallForeign { .. }
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::Perform { .. }
        | SpecExprKind::ReadOwnerEvidence => Some(0),
        SpecExprKind::App { func, arg, .. } => Some(
            count_field_only_uses(func, base_name, field_label, field_idx)?
                + count_field_only_uses(arg, base_name, field_label, field_idx)?,
        ),
        SpecExprKind::Binary(BinOp::And | BinOp::Or, l, r) => {
            if mentions_local(r, base_name) {
                return None;
            }
            count_field_only_uses(l, base_name, field_label, field_idx)
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => Some(
            count_field_only_uses(l, base_name, field_label, field_idx)?
                + count_field_only_uses(r, base_name, field_label, field_idx)?,
        ),
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e) => count_field_only_uses(e, base_name, field_label, field_idx),
        SpecExprKind::Tuple(xs) | SpecExprKind::List(xs) => {
            let mut n = 0;
            for x in xs {
                n += count_field_only_uses(x, base_name, field_label, field_idx)?;
            }
            Some(n)
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            let mut n = 0;
            for (_, x) in fields {
                n += count_field_only_uses(x, base_name, field_label, field_idx)?;
            }
            Some(n)
        }
        SpecExprKind::Storage(_, args, _) => {
            let mut n = 0;
            for a in args {
                n += count_field_only_uses(a, base_name, field_label, field_idx)?;
            }
            Some(n)
        }
        _ => (!mentions_local(expr, base_name)).then_some(0),
    }
}

fn mentions_local(expr: &SpecExpr, name: &str) -> bool {
    let mut used = BTreeSet::new();
    super::ownership::collect_used_locals(expr, &BTreeMap::new(), &mut used);
    used.contains(name)
}

/// Identifies managed `Ptr` parameters of a self-tail-recursive `MustTail` function
/// that are strictly read-only across the entire body (never stored, returned, or
/// passed to non-self calls), allowing the internal `tailcc` worker to borrow them
/// with zero reference-count traffic.
pub(super) fn find_readonly_tail_params(
    program: &Program,
    catalog: &mut UnboxedCatalog,
    sym: &SymbolId,
    def: &SpecializedDef,
    sig: &FnSig,
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let SpecExprKind::Lambda { params, body } = &def.body.kind else {
        return out;
    };
    if params.len() != sig.params.len() {
        return out;
    }
    for (idx, ((_, pty), param)) in sig.params.iter().zip(params.iter()).enumerate() {
        if *pty != LlvmType::Ptr {
            continue;
        }
        let SpecPat::Bind(pname) = &param.pat else {
            continue;
        };
        let mut ro = BTreeSet::new();
        ro.insert(pname.clone());
        if expr_is_strictly_readonly(program, catalog, body, sym, idx, &ro, true) {
            out.insert(idx);
        }
    }
    out
}

fn is_scalar_expr(program: &Program, catalog: &mut UnboxedCatalog, expr: &SpecExpr) -> bool {
    expr.ty.as_ref().is_some_and(|t| {
        let ty = catalog.resolve_type(program, t);
        !catalog.is_managed(ty)
    })
}

fn is_ro_projection_chain(expr: &SpecExpr, ro: &BTreeSet<String>) -> bool {
    match &strip_wrappers(expr).kind {
        SpecExprKind::Local(n) => ro.contains(n),
        SpecExprKind::FieldOffset { record, .. } | SpecExprKind::FieldByLabel { record, .. } => {
            is_ro_projection_chain(record, ro)
        }
        _ => false,
    }
}

fn pat_has_list_slice_alloc(pat: &SpecPat) -> bool {
    match pat {
        SpecPat::List(_, Some(_)) => true,
        SpecPat::List(elems, None) | SpecPat::Tuple(elems) => {
            elems.iter().any(pat_has_list_slice_alloc)
        }
        SpecPat::Con { args, .. } => args.iter().any(pat_has_list_slice_alloc),
        SpecPat::Record { fields, .. } => {
            fields.iter().any(|(_, _, p)| pat_has_list_slice_alloc(p))
        }
        SpecPat::As(inner, _) => pat_has_list_slice_alloc(inner),
        SpecPat::Or(alts) => alts.iter().any(pat_has_list_slice_alloc),
        SpecPat::Wild | SpecPat::Bind(_) | SpecPat::Lit(_) => false,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind verification for strictly read-only tail parameters"
)]
fn expr_is_strictly_readonly(
    program: &Program,
    catalog: &mut UnboxedCatalog,
    expr: &SpecExpr,
    self_sym: &SymbolId,
    param_idx: usize,
    ro: &BTreeSet<String>,
    in_tail: bool,
) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) => !ro.contains(n),
        SpecExprKind::Lit(_)
        | SpecExprKind::Var(_)
        | SpecExprKind::ServiceTag(_)
        | SpecExprKind::Label(_)
        | SpecExprKind::Construct { .. }
        | SpecExprKind::CallDirect { .. }
        | SpecExprKind::CallFallback { .. }
        | SpecExprKind::CallForeign { .. }
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::Perform { .. }
        | SpecExprKind::ReadOwnerEvidence => true,
        SpecExprKind::FieldOffset { record, .. } | SpecExprKind::FieldByLabel { record, .. } => {
            if is_ro_projection_chain(record, ro) {
                is_scalar_expr(program, catalog, expr)
            } else {
                expr_is_strictly_readonly(program, catalog, record, self_sym, param_idx, ro, false)
            }
        }
        SpecExprKind::If(c, t, e) => {
            expr_is_strictly_readonly(program, catalog, c, self_sym, param_idx, ro, false)
                && expr_is_strictly_readonly(program, catalog, t, self_sym, param_idx, ro, in_tail)
                && expr_is_strictly_readonly(program, catalog, e, self_sym, param_idx, ro, in_tail)
        }
        SpecExprKind::Match(scrut, arms) => {
            let scrut_is_ro = matches!(
                &strip_wrappers(scrut).kind,
                SpecExprKind::Local(n) if ro.contains(n)
            );
            if !scrut_is_ro
                && !expr_is_strictly_readonly(
                    program, catalog, scrut, self_sym, param_idx, ro, false,
                )
            {
                return false;
            }
            arms.iter().all(|arm| {
                let mut arm_ro = ro.clone();
                let mut names = Vec::new();
                collect_pat_binders(&arm.pat, &mut names);
                if scrut_is_ro {
                    if pat_has_list_slice_alloc(&arm.pat) {
                        return false;
                    }
                    for n in names {
                        arm_ro.insert(n.to_owned());
                    }
                } else {
                    for n in names {
                        arm_ro.remove(n);
                    }
                }
                arm.guard.as_ref().is_none_or(|g| {
                    expr_is_strictly_readonly(
                        program, catalog, g, self_sym, param_idx, &arm_ro, false,
                    )
                }) && expr_is_strictly_readonly(
                    program, catalog, &arm.body, self_sym, param_idx, &arm_ro, in_tail,
                )
            })
        }
        SpecExprKind::App { .. } => {
            if in_tail
                && let Some((head, args)) = extract_app_chain_sym(expr)
                && head == self_sym
                && param_idx < args.len()
            {
                return args.iter().enumerate().all(|(i, a)| {
                    if i == param_idx && is_ro_projection_chain(a, ro) {
                        true
                    } else {
                        expr_is_strictly_readonly(
                            program, catalog, a, self_sym, param_idx, ro, false,
                        )
                    }
                });
            }
            let SpecExprKind::App { func, arg, .. } = &expr.kind else {
                unreachable!()
            };
            expr_is_strictly_readonly(program, catalog, func, self_sym, param_idx, ro, false)
                && expr_is_strictly_readonly(program, catalog, arg, self_sym, param_idx, ro, false)
        }
        SpecExprKind::Binary(_, l, r) => {
            expr_is_strictly_readonly(program, catalog, l, self_sym, param_idx, ro, false)
                && expr_is_strictly_readonly(program, catalog, r, self_sym, param_idx, ro, false)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. } => {
            expr_is_strictly_readonly(program, catalog, e, self_sym, param_idx, ro, in_tail)
        }
        SpecExprKind::Tuple(xs) | SpecExprKind::List(xs) => xs.iter().all(|x| {
            expr_is_strictly_readonly(program, catalog, x, self_sym, param_idx, ro, false)
        }),
        SpecExprKind::Record { fields, .. } => fields.iter().all(|(_, x)| {
            expr_is_strictly_readonly(program, catalog, x, self_sym, param_idx, ro, false)
        }),
        SpecExprKind::Block(stmts, tail) => {
            let mut inner_ro = ro.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        if !expr_is_strictly_readonly(
                            program, catalog, value, self_sym, param_idx, &inner_ro, false,
                        ) {
                            return false;
                        }
                        let mut names = Vec::new();
                        collect_pat_binders(pat, &mut names);
                        for n in names {
                            inner_ro.remove(n);
                        }
                    }
                    SpecStmt::Expr(value) => {
                        if !expr_is_strictly_readonly(
                            program, catalog, value, self_sym, param_idx, &inner_ro, false,
                        ) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            expr_is_strictly_readonly(
                program, catalog, tail, self_sym, param_idx, &inner_ro, in_tail,
            )
        }
        _ => false,
    }
}

fn extract_app_chain_sym(expr: &SpecExpr) -> Option<(&SymbolId, Vec<&SpecExpr>)> {
    let mut args = Vec::new();
    let mut cur = expr;
    while let SpecExprKind::App { func, arg, .. } = &strip_wrappers(cur).kind {
        args.push(arg.as_ref());
        cur = func.as_ref();
    }
    let SpecExprKind::CallDirect { target, dicts } = &strip_wrappers(cur).kind else {
        return None;
    };
    if !dicts.is_empty() {
        return None;
    }
    args.reverse();
    Some((target, args))
}
