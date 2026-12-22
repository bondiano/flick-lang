//! Scalar replacement of temporary immutable records and tuples: a local
//! record whose every use reads a field, or a local tuple whose every use
//! destructures it, becomes one local per part. Its identity is never
//! observed, so no object needs to exist.

use std::collections::HashMap;

use super::types::filter_binder_types;
use super::walk::{applied, rename, size, total};
use crate::ir::{Arm, Expr, ExprKind, Lit, Pat, Stmt};
use flick_ir::{Arith, BinOp, IrType, Num, TypeRef};

/// Max IR size of a pure branching tuple `let (a, b) = <if/match>` that may be
/// split into one `let` per non-wild binder so downstream variant SROA can
/// scalarize each component independently.
const BRANCH_TUPLE_MAX_SIZE: usize = 28;

/// Splits the records and tuples bound in `stmts` that only feed reads of
/// their parts; whether anything changed.
pub fn split(stmts: &mut Vec<Stmt>, result: &mut Expr) -> bool {
    let mut changed = false;
    let mut i = 0;
    while i < stmts.len() {
        if let Some(lets) = split_branching_tuple(&stmts[i]) {
            let count = lets.len();
            stmts.splice(i..=i, lets);
            i += count;
            changed = true;
            continue;
        }
        let parts = match &stmts[i] {
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } => match &value.kind {
                ExprKind::Record(fields)
                    if only(stmts, i, result, name, &|e| field_of(e, name)) =>
                {
                    Some((name.clone(), fields.clone()))
                }
                ExprKind::Tuple(items) if only(stmts, i, result, name, &|_| false) => Some((
                    name.clone(),
                    items
                        .iter()
                        .enumerate()
                        .map(|(k, e)| (k.to_string(), e.clone()))
                        .collect(),
                )),
                _ => None,
            },
            _ => None,
        };
        let Some((name, parts)) = parts else {
            i += 1;
            continue;
        };
        let local = |part: &str| format!("{name}${part}");
        let part_types: HashMap<String, Option<TypeRef>> = parts
            .iter()
            .map(|(part, value)| (part.clone(), value.ty.clone()))
            .collect();
        let lets: Vec<Stmt> = parts
            .iter()
            .map(|(part, value)| {
                let n = local(part);
                let bt = value.ty.clone().map_or_default(|t| vec![(n.clone(), t)]);
                Stmt::let_typed(Pat::Bind(n), bt, value.clone())
            })
            .collect();
        let count = lets.len();
        let rest: Vec<Stmt> = stmts
            .drain(i + 1..)
            .flat_map(|stmt| replace_stmt(stmt, &name, &local, &part_types))
            .collect();
        stmts.splice(i..=i, lets);
        stmts.extend(rest);
        replace(result, &name, &local);
        i += count;
        changed = true;
    }
    changed
}

/// Whether every read of `name` after statement `i` is a part of it: a
/// field read `is_part` accepts, or `let (a, b) = name`.
fn only(
    stmts: &[Stmt],
    i: usize,
    result: &Expr,
    name: &str,
    is_part: &dyn Fn(&Expr) -> bool,
) -> bool {
    let mut total = result.uses(name);
    let mut parts = parts(result, is_part);
    for stmt in &stmts[i + 1..] {
        match stmt {
            Stmt::Let {
                pat: Pat::Tuple(_),
                value:
                    Expr {
                        kind: ExprKind::Local(l),
                        ..
                    },
                ..
            } if l == name => {
                total += 1;
                parts += 1;
            }
            Stmt::Let { value: v, .. }
            | Stmt::Var { value: v, .. }
            | Stmt::Assign(_, v)
            | Stmt::Expr(v)
            | Stmt::Fun { value: v, .. } => {
                total += v.uses(name);
                parts += self::parts(v, is_part);
            }
        }
    }
    total > 0 && total == parts
}

fn parts(e: &Expr, is_part: &dyn Fn(&Expr) -> bool) -> usize {
    let mut n = 0;
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if is_part(cur) {
            n += 1;
            continue;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    n
}

fn field_of(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Field(inner, _) if matches!(&inner.kind, ExprKind::Local(l) if l == name))
}

/// `stmt` with the parts of `name` read from their locals; `let (a, b) = t`
/// of a split tuple becomes one `let` per part.
fn replace_stmt(
    stmt: Stmt,
    name: &str,
    local: &dyn Fn(&str) -> String,
    part_types: &HashMap<String, Option<TypeRef>>,
) -> Vec<Stmt> {
    match stmt {
        Stmt::Let {
            pat: Pat::Tuple(pats),
            binder_types,
            value,
        } if matches!(&value.kind, ExprKind::Local(l) if l == name) => {
            let (_, span, tup_ty) = value.into_parts();
            let elem_tys = match tup_ty.as_deref() {
                Some(IrType::Tuple(ts)) if ts.len() == pats.len() => Some(ts),
                _ => None,
            };
            pats.into_iter()
                .enumerate()
                .map(|(k, p)| {
                    let key = k.to_string();
                    let bt = filter_binder_types(&p, &binder_types);
                    let ty = elem_tys
                        .and_then(|ts| ts.get(k).cloned())
                        .or_else(|| part_types.get(&key).cloned().flatten());
                    Stmt::let_typed(p, bt, Expr::with_ty(ExprKind::Local(local(&key)), span, ty))
                })
                .collect()
        }
        Stmt::Let {
            pat: p,
            binder_types,
            value: mut v,
        } => {
            replace(&mut v, name, local);
            vec![Stmt::Let {
                pat: p,
                binder_types,
                value: v,
            }]
        }
        Stmt::Expr(mut v) => {
            replace(&mut v, name, local);
            vec![Stmt::Expr(v)]
        }
        Stmt::Var {
            name: x,
            ty,
            value: mut v,
        } => {
            replace(&mut v, name, local);
            vec![Stmt::Var {
                name: x,
                ty,
                value: v,
            }]
        }
        Stmt::Assign(x, mut v) => {
            replace(&mut v, name, local);
            vec![Stmt::Assign(x, v)]
        }
        Stmt::Fun {
            name: f,
            rec,
            type_params,
            dicts,
            dict_constraints,
            ty,
            mut value,
        } => {
            replace(&mut value, name, local);
            vec![Stmt::Fun {
                name: f,
                rec,
                type_params,
                dicts,
                dict_constraints,
                ty,
                value,
            }]
        }
    }
}

fn replace(e: &mut Expr, name: &str, local: &dyn Fn(&str) -> String) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Field(inner, label) = &cur.kind
            && matches!(&inner.kind, ExprKind::Local(l) if l == name)
        {
            cur.kind = ExprKind::Local(local(label));
            continue;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

/// Splits `let (a, b, ...) = <pure branching tuple>` into one `let` per
/// non-wild binder when the RHS is small, pure, and every branch ends in a
/// tuple literal of matching arity.
fn split_branching_tuple(stmt: &Stmt) -> Option<Vec<Stmt>> {
    let Stmt::Let {
        pat: Pat::Tuple(pats),
        binder_types,
        value,
    } = stmt
    else {
        return None;
    };
    if pats.len() < 2
        || !matches!(
            value.kind,
            ExprKind::Match(..) | ExprKind::If(..) | ExprKind::Block(..)
        )
        || !pats.iter().all(|p| matches!(p, Pat::Bind(_) | Pat::Wild))
        || size(value) > BRANCH_TUPLE_MAX_SIZE
        || !pure_branching_tuple(value, pats.len())
    {
        return None;
    }
    // Avoid shadowing any free local in `value` when emitting sequential `let`s.
    let mut seen_binders: Vec<&str> = Vec::new();
    for p in pats {
        if let Pat::Bind(name) = p {
            if value.uses(name) > 0 || seen_binders.contains(&name.as_str()) {
                return None;
            }
            seen_binders.push(name.as_str());
        }
    }
    let elem_tys = match value.ty.as_deref() {
        Some(IrType::Tuple(ts)) if ts.len() == pats.len() => Some(ts),
        _ => None,
    };
    let mut lets = Vec::new();
    for (k, pat) in pats.iter().enumerate() {
        let Pat::Bind(name) = pat else {
            continue;
        };
        let bt = filter_binder_types(pat, binder_types);
        let elem_ty = elem_tys
            .and_then(|ts| ts.get(k).cloned())
            .or_else(|| bt.first().map(|(_, t)| t.clone()));
        let mut projected = project_branching_tuple(value, k, elem_ty.as_ref());
        if k > 0 {
            rename(&mut projected, &format!("$t{k}"));
        }
        lets.push(Stmt::let_typed(Pat::Bind(name.clone()), bt, projected));
    }
    Some(lets)
}

fn is_total_or_nonzero_div(op: BinOp, rhs: &Expr) -> bool {
    if matches!(op, BinOp::Arith(Arith::Div | Arith::Rem, Num::BigInt)) {
        return matches!(&rhs.kind, ExprKind::Lit(Lit::BigInt(s)) if s != "0");
    }
    if matches!(op, BinOp::Arith(Arith::Div | Arith::Rem, _)) {
        return matches!(&rhs.kind, ExprKind::Lit(Lit::Int(n)) if *n != 0);
    }
    total(op)
}

fn is_pure_branch_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Label(_)
        | ExprKind::ServiceTag(_) => true,
        ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().all(is_pure_branch_expr),
        ExprKind::Record(fields) => fields.iter().all(|(_, v)| is_pure_branch_expr(v)),
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            is_pure_branch_expr(inner)
        }
        ExprKind::Binary(op, l, r) => {
            is_total_or_nonzero_div(*op, r) && is_pure_branch_expr(l) && is_pure_branch_expr(r)
        }
        ExprKind::App { .. } => {
            applied(e).is_some_and(|(_, args)| args.into_iter().all(is_pure_branch_expr))
        }
        ExprKind::If(c, t, f) => {
            is_pure_branch_expr(c) && is_pure_branch_expr(t) && is_pure_branch_expr(f)
        }
        ExprKind::Match(s, arms) => {
            !arms.is_empty()
                && is_pure_branch_expr(s)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(is_pure_branch_expr) && is_pure_branch_expr(&a.body)
                })
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| {
                matches!(
                    s,
                    Stmt::Let { pat, value, .. } if pat.irrefutable() && is_pure_branch_expr(value)
                )
            }) && is_pure_branch_expr(tail)
        }
        _ => false,
    }
}

fn pure_branching_tuple(e: &Expr, arity: usize) -> bool {
    match &e.kind {
        ExprKind::Tuple(items) => items.len() == arity && items.iter().all(is_pure_branch_expr),
        ExprKind::If(c, t, f) => {
            is_pure_branch_expr(c)
                && pure_branching_tuple(t, arity)
                && pure_branching_tuple(f, arity)
        }
        ExprKind::Match(s, arms) => {
            !arms.is_empty()
                && is_pure_branch_expr(s)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(is_pure_branch_expr)
                        && pure_branching_tuple(&a.body, arity)
                })
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| {
                matches!(
                    s,
                    Stmt::Let { pat, value, .. } if pat.irrefutable() && is_pure_branch_expr(value)
                )
            }) && pure_branching_tuple(tail, arity)
        }
        _ => false,
    }
}

fn project_branching_tuple(e: &Expr, index: usize, elem_ty: Option<&TypeRef>) -> Expr {
    match &e.kind {
        ExprKind::Tuple(items) => items[index].clone(),
        ExprKind::If(c, t, f) => Expr::with_ty(
            ExprKind::If(
                c.clone(),
                Box::new(project_branching_tuple(t, index, elem_ty)),
                Box::new(project_branching_tuple(f, index, elem_ty)),
            ),
            e.span,
            elem_ty.cloned(),
        ),
        ExprKind::Match(s, arms) => Expr::with_ty(
            ExprKind::Match(
                s.clone(),
                arms.iter()
                    .map(|a| Arm {
                        pat: a.pat.clone(),
                        binder_types: a.binder_types.clone(),
                        guard: a.guard.clone(),
                        body: project_branching_tuple(&a.body, index, elem_ty),
                    })
                    .collect(),
            ),
            e.span,
            elem_ty.cloned(),
        ),
        ExprKind::Block(stmts, tail) => Expr::with_ty(
            ExprKind::Block(
                stmts.clone(),
                Box::new(project_branching_tuple(tail, index, elem_ty)),
            ),
            e.span,
            elem_ty.cloned(),
        ),
        _ => unreachable!("verified by pure_branching_tuple"),
    }
}
