//! Type substitution and template matching helpers for optimization passes.

use std::collections::BTreeMap;

#[cfg(feature = "typed-ir")]
use flick_ir::{Arm, Constructor, ExprKind, Stmt, TypeInterner};
use flick_ir::{Expr, IrType, Pat, TypeRef};

/// Substitutes free type variables in `e` according to `subst`.
#[cfg(not(feature = "typed-ir"))]
pub(super) fn subst_types(_e: &mut Expr, _subst: &[(&str, &TypeRef)]) {}

/// Substitutes free type variables in `e` according to `subst`.
#[cfg(feature = "typed-ir")]
pub(super) fn subst_types(e: &mut Expr, subst: &[(&str, &TypeRef)]) {
    if subst.is_empty() {
        return;
    }
    let mut interner = TypeInterner::new();
    subst_expr(e, subst, &mut interner);
}

#[cfg(feature = "typed-ir")]
fn subst_expr(e: &mut Expr, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) {
    if let Some(ty) = &mut e.ty {
        *ty = ty.substitute(subst, interner);
    }
    match &mut e.kind {
        ExprKind::Global { type_args, .. } | ExprKind::Method { type_args, .. } => {
            for arg in type_args {
                *arg = arg.substitute(subst, interner);
            }
        }
        ExprKind::Con(con) => subst_con(con, subst, interner),
        ExprKind::Lambda { params, body } => {
            for p in params {
                if let Some(ty) = &mut p.ty {
                    *ty = ty.substitute(subst, interner);
                }
                for (_, ty) in &mut p.binder_types {
                    *ty = ty.substitute(subst, interner);
                }
                subst_pat(&mut p.pat, subst, interner);
            }
            subst_expr(body, subst, interner);
        }
        ExprKind::Block(stmts, result) => {
            for stmt in stmts {
                subst_stmt(stmt, subst, interner);
            }
            subst_expr(result, subst, interner);
        }
        ExprKind::Match(scrutinee, arms) => {
            subst_expr(scrutinee, subst, interner);
            for arm in arms {
                subst_arm(arm, subst, interner);
            }
        }
        ExprKind::Handle(h) => {
            for handled in &mut h.effects {
                for op in &mut handled.operations {
                    subst_expr(&mut op.function, subst, interner);
                }
            }
            subst_expr(&mut h.body, subst, interner);
            if let Some(ret) = &mut h.ret {
                subst_expr(ret, subst, interner);
            }
            for arm in &mut h.errors {
                subst_arm(arm, subst, interner);
            }
        }
        ExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => {
            if let Some(stop) = stop {
                subst_expr(stop, subst, interner);
            }
            subst_pat(pat, subst, interner);
            for (_, ty) in binder_types {
                *ty = ty.substitute(subst, interner);
            }
            subst_expr(source, subst, interner);
            subst_expr(body, subst, interner);
        }
        _ => e.each_child_mut(&mut |c| subst_expr(c, subst, interner)),
    }
}

#[cfg(feature = "typed-ir")]
fn subst_stmt(stmt: &mut Stmt, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) {
    match stmt {
        Stmt::Let {
            pat,
            binder_types,
            value,
        } => {
            subst_pat(pat, subst, interner);
            for (_, ty) in binder_types {
                *ty = ty.substitute(subst, interner);
            }
            subst_expr(value, subst, interner);
        }
        Stmt::Var { ty, value, .. } => {
            if let Some(ty) = ty {
                *ty = ty.substitute(subst, interner);
            }
            subst_expr(value, subst, interner);
        }
        Stmt::Assign(_, value) | Stmt::Expr(value) => subst_expr(value, subst, interner),
        Stmt::Fun {
            type_params,
            dict_constraints,
            ty,
            value,
            ..
        } => {
            let filtered: Vec<(&str, &TypeRef)> = if type_params.is_empty() {
                subst.to_vec()
            } else {
                subst
                    .iter()
                    .copied()
                    .filter(|&(k, _)| !type_params.iter().any(|p| p == k))
                    .collect()
            };
            if filtered.is_empty() {
                return;
            }
            for c in dict_constraints {
                for arg in &mut c.args {
                    *arg = arg.substitute(&filtered, interner);
                }
            }
            if let Some(ty) = ty {
                *ty = ty.substitute(&filtered, interner);
            }
            subst_expr(value, &filtered, interner);
        }
    }
}

#[cfg(feature = "typed-ir")]
fn subst_arm(arm: &mut Arm, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) {
    subst_pat(&mut arm.pat, subst, interner);
    for (_, ty) in &mut arm.binder_types {
        *ty = ty.substitute(subst, interner);
    }
    if let Some(guard) = &mut arm.guard {
        subst_expr(guard, subst, interner);
    }
    subst_expr(&mut arm.body, subst, interner);
}

#[cfg(feature = "typed-ir")]
fn subst_con(con: &mut Constructor, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) {
    for f in &mut con.fields {
        *f = f.substitute(subst, interner);
    }
    for a in &mut con.type_args {
        *a = a.substitute(subst, interner);
    }
}

#[cfg(feature = "typed-ir")]
fn subst_pat(pat: &mut Pat, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) {
    match pat {
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => {}
        Pat::Tuple(items) | Pat::Or(items) => {
            for p in items {
                subst_pat(p, subst, interner);
            }
        }
        Pat::List(items, rest) => {
            for p in items.iter_mut().chain(rest.as_deref_mut()) {
                subst_pat(p, subst, interner);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                subst_pat(p, subst, interner);
            }
        }
        Pat::Con(con, items) => {
            subst_con(con, subst, interner);
            for p in items {
                subst_pat(p, subst, interner);
            }
        }
        Pat::As(inner, _) => subst_pat(inner, subst, interner),
    }
}

/// Matches free type variables in `template` against `concrete` into `out`.
#[cfg(not(feature = "typed-ir"))]
pub(super) fn match_type(
    _template: &IrType,
    _concrete: &TypeRef,
    _out: &mut BTreeMap<String, TypeRef>,
) {
}

/// Matches free type variables in `template` against `concrete` into `out`.
#[cfg(feature = "typed-ir")]
#[allow(clippy::too_many_lines)]
pub(super) fn match_type(
    template: &IrType,
    concrete: &TypeRef,
    out: &mut BTreeMap<String, TypeRef>,
) {
    match (template, &**concrete) {
        (IrType::Var(v), _) => {
            out.entry(v.clone()).or_insert_with(|| concrete.clone());
        }
        (
            IrType::Named {
                module: m1,
                name: n1,
                args: a1,
            },
            IrType::Named {
                module: m2,
                name: n2,
                args: a2,
            },
        ) if m1 == m2 && n1 == n2 && a1.len() == a2.len() => {
            for (t, c) in a1.iter().zip(a2) {
                match_type(t, c, out);
            }
        }
        (
            IrType::App { head: h1, args: a1 },
            IrType::Named {
                module,
                name,
                args: a2,
            },
        ) if a2.len() >= a1.len() => {
            let split = a2.len() - a1.len();
            let head_concrete = TypeRef::new(IrType::Named {
                module: module.clone(),
                name: name.clone(),
                args: a2[..split].to_vec(),
            });
            match_type(h1, &head_concrete, out);
            for (t, c) in a1.iter().zip(&a2[split..]) {
                match_type(t, c, out);
            }
        }
        (IrType::App { head: h1, args: a1 }, IrType::App { head: h2, args: a2 })
            if a2.len() >= a1.len() =>
        {
            let split = a2.len() - a1.len();
            if split == 0 {
                match_type(h1, h2, out);
            } else {
                let head_concrete = TypeRef::new(IrType::App {
                    head: h2.clone(),
                    args: a2[..split].to_vec(),
                });
                match_type(h1, &head_concrete, out);
            }
            for (t, c) in a1.iter().zip(&a2[split..]) {
                match_type(t, c, out);
            }
        }
        (
            IrType::Fun {
                param: p1,
                result: r1,
                ..
            },
            IrType::Fun {
                param: p2,
                result: r2,
                ..
            },
        ) => {
            match_type(p1, p2, out);
            match_type(r1, r2, out);
        }
        (IrType::Tuple(a1), IrType::Tuple(a2)) if a1.len() == a2.len() => {
            for (t, c) in a1.iter().zip(a2) {
                match_type(t, c, out);
            }
        }
        (
            IrType::Record {
                fields: f1,
                tail: t1,
            },
            IrType::Record {
                fields: f2,
                tail: t2,
            },
        ) => {
            for (l1, ty1) in f1 {
                if let Some((_, ty2)) = f2.iter().find(|(l2, _)| l2 == l1) {
                    match_type(ty1, ty2, out);
                }
            }
            if let Some(tail_var) = t1 {
                let extra: Vec<(String, TypeRef)> = f2
                    .iter()
                    .filter(|(l2, _)| !f1.iter().any(|(l1, _)| l1 == l2))
                    .cloned()
                    .collect();
                if extra.is_empty() {
                    if let Some(tv2) = t2 {
                        out.entry(tail_var.clone())
                            .or_insert_with(|| TypeRef::new(IrType::Var(tv2.clone())));
                    } else {
                        out.entry(tail_var.clone()).or_insert_with(|| {
                            TypeRef::new(IrType::Record {
                                fields: Vec::new(),
                                tail: None,
                            })
                        });
                    }
                } else {
                    out.entry(tail_var.clone()).or_insert_with(|| {
                        TypeRef::new(IrType::Record {
                            fields: extra,
                            tail: t2.clone(),
                        })
                    });
                }
            }
        }
        (IrType::Forall { vars, body: b1, .. }, IrType::Forall { body: b2, .. }) => {
            let mut inner = BTreeMap::new();
            match_type(b1, b2, &mut inner);
            for (k, v) in inner {
                if !vars.iter().any(|bv| bv == &k) {
                    out.entry(k).or_insert(v);
                }
            }
        }
        _ => {}
    }
}

/// Filters `binder_types` to only the binders present in `pat`.
#[cfg(not(feature = "typed-ir"))]
pub(super) fn filter_binder_types(
    _pat: &Pat,
    _binder_types: &[(String, TypeRef)],
) -> Vec<(String, TypeRef)> {
    Vec::new()
}

/// Filters `binder_types` to only the binders present in `pat`.
#[cfg(feature = "typed-ir")]
pub(super) fn filter_binder_types(
    pat: &Pat,
    binder_types: &[(String, TypeRef)],
) -> Vec<(String, TypeRef)> {
    if binder_types.is_empty() {
        return Vec::new();
    }
    let mut names = Vec::new();
    pat.binders(&mut names);
    binder_types
        .iter()
        .filter(|(n, _)| names.contains(&n.as_str()))
        .cloned()
        .collect()
}

/// Returns `true` if `ty` contains any free type variable.
#[cfg(feature = "typed-ir")]
pub(super) fn has_free_type_var(ty: &IrType) -> bool {
    !type_vars_bound(ty, &mut Vec::new())
}

/// Returns `true` if every free type variable inside `e` is present in `allowed`.
#[cfg(feature = "typed-ir")]
pub(super) fn all_free_type_vars_in<'a>(e: &'a Expr, allowed: &[&'a str]) -> bool {
    let mut bound: Vec<&'a str> = allowed.to_vec();
    expr_type_vars_bound(e, &mut bound)
}

#[cfg(feature = "typed-ir")]
fn type_vars_bound<'a>(ty: &'a IrType, bound: &mut Vec<&'a str>) -> bool {
    match ty {
        IrType::Var(v) => bound.iter().any(|b| b == v),
        IrType::Named { args, .. } | IrType::Tuple(args) => {
            args.iter().all(|a| type_vars_bound(a, bound))
        }
        IrType::App { head, args } => {
            type_vars_bound(head, bound) && args.iter().all(|a| type_vars_bound(a, bound))
        }
        IrType::Fun { param, result, .. } => {
            type_vars_bound(param, bound) && type_vars_bound(result, bound)
        }
        IrType::Record { fields, tail } => {
            tail.as_deref().is_none_or(|t| bound.contains(&t))
                && fields.iter().all(|(_, f)| type_vars_bound(f, bound))
        }
        IrType::Forall {
            vars,
            constraints,
            body,
        } => {
            let mark = bound.len();
            bound.extend(vars.iter().map(String::as_str));
            let ok = constraints
                .iter()
                .all(|c| c.args.iter().all(|a| type_vars_bound(a, bound)))
                && type_vars_bound(body, bound);
            bound.truncate(mark);
            ok
        }
        IrType::Exists {
            binder,
            contract,
            body,
        } => {
            let ok_contract = type_vars_bound(contract, bound);
            if !ok_contract {
                return false;
            }
            let mark = bound.len();
            bound.push(binder.as_str());
            let ok = type_vars_bound(body, bound);
            bound.truncate(mark);
            ok
        }
    }
}

#[cfg(feature = "typed-ir")]
fn con_type_vars_bound<'a>(con: &'a Constructor, bound: &mut Vec<&'a str>) -> bool {
    con.fields.iter().all(|f| type_vars_bound(f, bound))
        && con.type_args.iter().all(|a| type_vars_bound(a, bound))
}

#[cfg(feature = "typed-ir")]
fn pat_type_vars_bound<'a>(pat: &'a Pat, bound: &mut Vec<&'a str>) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => true,
        Pat::Tuple(items) | Pat::Or(items) => items.iter().all(|p| pat_type_vars_bound(p, bound)),
        Pat::List(items, rest) => items
            .iter()
            .chain(rest.as_deref())
            .all(|p| pat_type_vars_bound(p, bound)),
        Pat::Record(fields) => fields.iter().all(|(_, p)| pat_type_vars_bound(p, bound)),
        Pat::Con(con, items) => {
            con_type_vars_bound(con, bound) && items.iter().all(|p| pat_type_vars_bound(p, bound))
        }
        Pat::As(inner, _) => pat_type_vars_bound(inner, bound),
    }
}

#[cfg(feature = "typed-ir")]
fn arm_type_vars_bound<'a>(arm: &'a Arm, bound: &mut Vec<&'a str>) -> bool {
    pat_type_vars_bound(&arm.pat, bound)
        && arm
            .binder_types
            .iter()
            .all(|(_, ty)| type_vars_bound(ty, bound))
        && arm
            .guard
            .as_ref()
            .is_none_or(|g| expr_type_vars_bound(g, bound))
        && expr_type_vars_bound(&arm.body, bound)
}

#[cfg(feature = "typed-ir")]
fn stmt_type_vars_bound<'a>(stmt: &'a Stmt, bound: &mut Vec<&'a str>) -> bool {
    match stmt {
        Stmt::Let {
            pat,
            binder_types,
            value,
        } => {
            pat_type_vars_bound(pat, bound)
                && binder_types
                    .iter()
                    .all(|(_, ty)| type_vars_bound(ty, bound))
                && expr_type_vars_bound(value, bound)
        }
        Stmt::Var { ty, value, .. } => {
            ty.as_ref().is_none_or(|t| type_vars_bound(t, bound))
                && expr_type_vars_bound(value, bound)
        }
        Stmt::Assign(_, value) | Stmt::Expr(value) => expr_type_vars_bound(value, bound),
        Stmt::Fun {
            type_params,
            dict_constraints,
            ty,
            value,
            ..
        } => {
            let mark = bound.len();
            bound.extend(type_params.iter().map(String::as_str));
            let ok = dict_constraints
                .iter()
                .all(|c| c.args.iter().all(|a| type_vars_bound(a, bound)))
                && ty.as_ref().is_none_or(|t| type_vars_bound(t, bound))
                && expr_type_vars_bound(value, bound);
            bound.truncate(mark);
            ok
        }
    }
}

#[cfg(feature = "typed-ir")]
fn expr_type_vars_bound<'a>(e: &'a Expr, bound: &mut Vec<&'a str>) -> bool {
    if let Some(ty) = &e.ty
        && !type_vars_bound(ty, bound)
    {
        return false;
    }
    match &e.kind {
        ExprKind::Global { type_args, .. } | ExprKind::Method { type_args, .. } => {
            type_args.iter().all(|a| type_vars_bound(a, bound))
        }
        ExprKind::Con(con) => con_type_vars_bound(con, bound),
        ExprKind::Lambda { params, body } => {
            params.iter().all(|p| {
                p.ty.as_ref().is_none_or(|t| type_vars_bound(t, bound))
                    && p.binder_types
                        .iter()
                        .all(|(_, ty)| type_vars_bound(ty, bound))
                    && pat_type_vars_bound(&p.pat, bound)
            }) && expr_type_vars_bound(body, bound)
        }
        ExprKind::Block(stmts, result) => {
            stmts.iter().all(|s| stmt_type_vars_bound(s, bound))
                && expr_type_vars_bound(result, bound)
        }
        ExprKind::Match(scrutinee, arms) => {
            expr_type_vars_bound(scrutinee, bound)
                && arms.iter().all(|a| arm_type_vars_bound(a, bound))
        }
        ExprKind::Handle(h) => {
            h.effects.iter().all(|eff| {
                eff.operations
                    .iter()
                    .all(|op| expr_type_vars_bound(&op.function, bound))
            }) && expr_type_vars_bound(&h.body, bound)
                && h.ret
                    .as_ref()
                    .is_none_or(|r| expr_type_vars_bound(r, bound))
                && h.errors.iter().all(|a| arm_type_vars_bound(a, bound))
        }
        ExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => {
            stop.as_ref().is_none_or(|s| expr_type_vars_bound(s, bound))
                && pat_type_vars_bound(pat, bound)
                && binder_types
                    .iter()
                    .all(|(_, ty)| type_vars_bound(ty, bound))
                && expr_type_vars_bound(source, bound)
                && expr_type_vars_bound(body, bound)
        }
        _ => {
            let mut ok = true;
            e.each_child(&mut |c| {
                if ok {
                    ok = expr_type_vars_bound(c, bound);
                }
            });
            ok
        }
    }
}
