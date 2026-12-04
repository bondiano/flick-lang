use flick_ir::{Expr, ExprKind, FileId, Param, Pat, Span, Stage, TypeRef};

use super::super::{SpecExpr, SpecExprKind, SpecParam, SpecPat, ValueRep};

pub(super) fn eligible(expr: &Expr, depth: usize, count: &mut usize) -> bool {
    *count += 1;
    if depth >= 64 || *count > 256 {
        return false;
    }
    match &expr.kind {
        ExprKind::Lambda { params, body } => {
            params
                .iter()
                .all(|p| p.stage == Stage::Pure && matches!(p.pat, Pat::Wild | Pat::Bind(_)))
                && eligible(body, depth + 1, count)
        }
        ExprKind::Lit(_) | ExprKind::Local(_) => true,
        ExprKind::Tuple(items) | ExprKind::List(items) => {
            items.iter().all(|e| eligible(e, depth + 1, count))
        }
        ExprKind::If(a, b, c) => [a, b, c].into_iter().all(|e| eligible(e, depth + 1, count)),
        ExprKind::Binary(_, a, b) => [a, b].into_iter().all(|e| eligible(e, depth + 1, count)),
        _ => false,
    }
}

fn concrete(rep: &ValueRep) -> Option<TypeRef> {
    match rep {
        ValueRep::Unboxed(ty) => Some(ty.clone()),
        ValueRep::Boxed => None,
    }
}

pub(super) fn capture(spec: &SpecExpr) -> Option<Expr> {
    if spec.ty != concrete(&spec.rep) {
        return None;
    }
    let kind = match &spec.kind {
        SpecExprKind::Lit(value) => ExprKind::Lit(value.clone()),
        SpecExprKind::Local(name) => ExprKind::Local(name.clone()),
        SpecExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(capture).collect::<Option<_>>()?),
        SpecExprKind::List(xs) => ExprKind::List(xs.iter().map(capture).collect::<Option<_>>()?),
        SpecExprKind::If(a, b, c) => ExprKind::If(
            Box::new(capture(a)?),
            Box::new(capture(b)?),
            Box::new(capture(c)?),
        ),
        SpecExprKind::Binary(op, a, b) => {
            ExprKind::Binary(*op, Box::new(capture(a)?), Box::new(capture(b)?))
        }
        SpecExprKind::Lambda { params, body } => {
            let param = |p: &SpecParam| {
                Some(Param {
                    pat: match &p.pat {
                        SpecPat::Wild => Pat::Wild,
                        SpecPat::Bind(n) => Pat::Bind(n.clone()),
                        _ => return None,
                    },
                    stage: p.stage,
                    ty: concrete(&p.rep),
                    binder_types: p
                        .binder_reps
                        .iter()
                        .map(|(n, r)| Some((n.clone(), concrete(r)?)))
                        .collect::<Option<_>>()?,
                })
            };
            ExprKind::Lambda {
                params: params.iter().map(param).collect::<Option<_>>()?,
                body: Box::new(capture(body)?),
            }
        }
        _ => return None,
    };
    Some(Expr::with_ty(
        kind,
        Span::new(FileId::default(), 0, 0),
        spec.ty.clone(),
    ))
}

/// The template owns the specialized code and concrete types. The current
/// source tree supplies each expression's file and offsets.
pub(super) fn materialize(template: &Expr, source: &Expr) -> Option<SpecExpr> {
    let children = |a: &[Expr], b: &[Expr]| {
        (a.len() == b.len())
            .then(|| {
                a.iter()
                    .zip(b)
                    .map(|(t, s)| materialize(t, s))
                    .collect::<Option<Vec<_>>>()
            })
            .flatten()
    };
    let kind = match (&template.kind, &source.kind) {
        (ExprKind::Lit(value), ExprKind::Lit(_)) => SpecExprKind::Lit(value.clone()),
        (ExprKind::Local(name), ExprKind::Local(_)) => SpecExprKind::Local(name.clone()),
        (ExprKind::Tuple(a), ExprKind::Tuple(b)) => SpecExprKind::Tuple(children(a, b)?),
        (ExprKind::List(a), ExprKind::List(b)) => SpecExprKind::List(children(a, b)?),
        (ExprKind::If(cond, yes, no), ExprKind::If(src_cond, src_yes, src_no)) => SpecExprKind::If(
            Box::new(materialize(cond, src_cond)?),
            Box::new(materialize(yes, src_yes)?),
            Box::new(materialize(no, src_no)?),
        ),
        (ExprKind::Binary(op, a, b), ExprKind::Binary(_, x, y)) => SpecExprKind::Binary(
            *op,
            Box::new(materialize(a, x)?),
            Box::new(materialize(b, y)?),
        ),
        (ExprKind::Lambda { params, body }, ExprKind::Lambda { body: src, .. }) => {
            let param = |p: &Param| {
                Some(SpecParam {
                    #[cfg(feature = "perceus")]
                    boxed_ty: None,
                    pat: match &p.pat {
                        Pat::Wild => SpecPat::Wild,
                        Pat::Bind(n) => SpecPat::Bind(n.clone()),
                        _ => return None,
                    },
                    stage: p.stage,
                    rep: p.ty.clone().map_or(ValueRep::Boxed, ValueRep::Unboxed),
                    binder_reps: p
                        .binder_types
                        .iter()
                        .map(|(n, t)| (n.clone(), ValueRep::Unboxed(t.clone())))
                        .collect(),
                })
            };
            SpecExprKind::Lambda {
                params: params.iter().map(param).collect::<Option<_>>()?,
                body: Box::new(materialize(body, src)?),
            }
        }
        _ => return None,
    };
    Some(SpecExpr::unboxed(kind, source.span, template.ty.clone()))
}
