//! Shaped inlining for built-in choosing functions that spare an intermediate object.

use super::{Foreign, applied_global, bind, prepare_lambda};
use crate::ir::{Expr, ExprKind, Pat, Stmt};
use crate::opt::devirt::built;
use crate::opt::known::{chooses, ends_in_data};
use crate::opt::walk::respan;
use flick_ir::TypeRef;

/// Whether `body` reads `name` once, to call it.
fn called_once(body: &Expr, name: &str) -> bool {
    fn called(e: &Expr, name: &str) -> bool {
        if let ExprKind::App { func, .. } = &e.kind
            && matches!(&func.kind, ExprKind::Local(l) if l == name)
        {
            return true;
        }
        let mut found = false;
        e.each_child(&mut |c| found |= called(c, name));
        found
    }
    body.uses(name) == 1 && called(body, name)
}

/// Whether `body` is, under its statements, a `match` of the local `name`.
fn takes_apart(body: &Expr, name: &str) -> bool {
    match &body.kind {
        ExprKind::Block(_, tail) => takes_apart(tail, name),
        ExprKind::Match(scrutinee, _) => {
            matches!(&scrutinee.kind, ExprKind::Local(l) if l == name)
        }
        _ => false,
    }
}

/// Puts `value` where `e` reads the local `name`.
fn substitute(e: &mut Expr, name: &str, value: &mut Option<Expr>) {
    if matches!(&e.kind, ExprKind::Local(l) if l == name) {
        if let Some(value) = value.take() {
            *e = value;
        }
        return;
    }
    e.each_child_mut(&mut |c| substitute(c, name, value));
}

/// Inlines, in `e`, the applications of built-in functions that choose what
/// they give, where that spares an object: a function written where it is
/// passed and called once is called where it is written, a constructor
/// passed to be taken apart is taken apart, and a result taken apart at
/// once is never built. `data` is the locals in scope bound to data, or to
/// a choice between data. Whether anything changed.
pub fn shaped(
    e: &mut Expr,
    foreign: &Foreign,
    fresh: &mut usize,
    data: &mut Vec<String>,
    preserve_types: bool,
) -> bool {
    let mut changed = false;
    if let ExprKind::Block(stmts, result) = &mut e.kind {
        let mark = data.len();
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Let { pat, value: v, .. } => {
                    changed |= shaped(v, foreign, fresh, data, preserve_types);
                    if let Pat::Bind(name) = pat
                        && (built(v) || chooses(v))
                    {
                        data.push(name.clone());
                    }
                }
                Stmt::Var { value: v, .. } | Stmt::Assign(_, v) | Stmt::Expr(v) => {
                    changed |= shaped(v, foreign, fresh, data, preserve_types);
                }
                Stmt::Fun { value, .. } => {
                    changed |= shaped(value, foreign, fresh, data, preserve_types);
                }
            }
        }
        changed |= shaped(result, foreign, fresh, data, preserve_types);
        data.truncate(mark);
        return changed;
    }
    e.each_child_mut(&mut |c| changed |= shaped(c, foreign, fresh, data, preserve_types));
    if let ExprKind::Match(scrutinee, _) = &mut e.kind {
        changed |= shape(scrutinee, foreign, fresh, data, true, preserve_types);
    }
    changed | shape(e, foreign, fresh, data, false, preserve_types)
}

/// Inlines the application `e` when it spares an object; `taken_apart`
/// tells that a `match` reads its result.
fn shape(
    e: &mut Expr,
    foreign: &Foreign,
    fresh: &mut usize,
    data: &[String],
    taken_apart: bool,
    preserve_types: bool,
) -> bool {
    let Some((module, name, type_args, args, piped)) = applied_global(e) else {
        return false;
    };
    let Some((type_params, params, mut body)) = foreign.body(module, name, true) else {
        return false;
    };
    if args.len() != params.len() {
        return false;
    }
    // which arguments are functions their parameter calls once
    let called: Vec<bool> = (params.iter().zip(&args))
        .map(|(p, a)| {
            matches!((&p.pat, &a.kind), (Pat::Bind(x), ExprKind::Lambda { .. }) if called_once(&body, x))
        })
        .collect();
    // an argument that is data, or a choice between data, given to be taken apart
    let known = |a: &Expr| {
        built(a) || chooses(a) || matches!(&a.kind, ExprKind::Local(l) if data.contains(l))
    };
    let apart = (params.iter().zip(&args))
        .any(|(p, a)| matches!(&p.pat, Pat::Bind(x) if known(a) && takes_apart(&body, x)));
    if !(called.contains(&true) || apart || (taken_apart && ends_in_data(&body))) {
        return false;
    }
    let type_args: Vec<TypeRef> = type_args.to_vec();
    let args: Vec<Expr> = args.into_iter().cloned().collect();
    respan(&mut body, e.span);
    let (params, mut body) = prepare_lambda(&type_params, params, body, &type_args, e.span, fresh);
    let last = params.len() - 1;
    let mut stmts = Vec::new();
    for (i, ((p, a), called)) in params.iter().zip(args).zip(called).enumerate() {
        match &p.pat {
            // made where it is called: making a function shows nothing
            Pat::Bind(x) if called => substitute(&mut body, x, &mut Some(a)),
            // the argument written first, of `a |> f`, is evaluated first
            _ if piped && i == last => stmts.insert(0, bind(p, a)),
            _ => stmts.push(bind(p, a)),
        }
    }
    let ty = preserve_types
        .then(|| e.ty.clone().or_else(|| body.ty.clone()))
        .flatten();
    *e = Expr::with_ty(ExprKind::Block(stmts, body), e.span, ty);
    true
}
