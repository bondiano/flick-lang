//! Shaped inlining for built-in choosing functions that spare an intermediate object.

use std::collections::HashMap;

use super::{Candidates, Foreign, applied_global, bind, plain, prepare_lambda};
use crate::ir::{Expr, ExprKind, Pat, Stmt};
use crate::opt::devirt::built;
use crate::opt::known::{chooses, ends_in_data};
use crate::opt::walk::{respan, size};
use flick_ir::TypeRef;

/// Max IR size of a non-matching built-in forwarding wrapper (such as
/// `Option.product`) inlined when given a known data argument.
const WRAPPER: usize = 12;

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

fn reads_mutable_var(e: &Expr) -> bool {
    let mut found = matches!(e.kind, ExprKind::Var(_) | ExprKind::Storage(_));
    if !found {
        e.each_child(&mut |c| found |= reads_mutable_var(c));
    }
    found
}

fn used_in_deferred(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Lambda { .. }
        | ExprKind::Loop { .. }
        | ExprKind::ControlLoop { .. }
        | ExprKind::Generate { .. }
        | ExprKind::Each { .. }
        | ExprKind::Handle(_)
        | ExprKind::Task(_) => e.uses(name) > 0,
        _ => {
            let mut inside = false;
            e.each_child(&mut |c| inside |= used_in_deferred(c, name));
            inside
        }
    }
}

/// Whether `body` only reads fields of `name`, reading each field at most once.
fn record_fields_read_at_most_once(body: &Expr, name: &str) -> bool {
    fn visit(e: &Expr, name: &str, seen: &mut Vec<String>, ok: &mut bool) {
        if !*ok {
            return;
        }
        if let ExprKind::Field(rec, rf) = &e.kind
            && matches!(&rec.kind, ExprKind::Local(l) if l == name)
        {
            if seen.contains(&rf.label) {
                *ok = false;
            } else {
                seen.push(rf.label.clone());
            }
            return;
        }
        if matches!(&e.kind, ExprKind::Local(l) if l == name) {
            *ok = false;
            return;
        }
        e.each_child(&mut |c| visit(c, name, seen, ok));
    }
    let mut seen = Vec::new();
    let mut ok = true;
    visit(body, name, &mut seen, &mut ok);
    ok && !seen.is_empty()
}

/// Whether `arg` is a record of pure lambdas/atoms whose fields `body` reads at
/// most once (e.g. `Option.match_ { onNone = ...; onSome = ... }`).
fn is_callback_record(body: &Expr, name: &str, arg: &Expr) -> bool {
    let ExprKind::Record(fields) = &arg.kind else {
        return false;
    };
    !fields.is_empty()
        && fields
            .iter()
            .any(|(_, v)| matches!(v.kind, ExprKind::Lambda { .. }))
        && fields.iter().all(|(_, v)| {
            matches!(
                v.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::Global { .. }
                    | ExprKind::Local(_)
                    | ExprKind::Lit(_)
                    | ExprKind::Con(_)
            )
        })
        && !reads_mutable_var(arg)
        && !used_in_deferred(body, name)
        && record_fields_read_at_most_once(body, name)
}

/// Whether `body` is, under its statements, a `match` of the local `name`.
pub(super) fn takes_apart(body: &Expr, name: &str) -> bool {
    match &body.kind {
        ExprKind::Block(_, tail) => takes_apart(tail, name),
        ExprKind::Match(scrutinee, _) => {
            matches!(&scrutinee.kind, ExprKind::Local(l) if l == name)
        }
        _ => false,
    }
}

/// Whether every branch of `e` ends in a tuple literal (such as `Option.partition_map`).
fn ends_in_tuple(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(_, tail) => ends_in_tuple(tail),
        ExprKind::If(_, then_br, else_br) => ends_in_tuple(then_br) && ends_in_tuple(else_br),
        ExprKind::Match(_, arms) => !arms.is_empty() && arms.iter().all(|a| ends_in_tuple(&a.body)),
        ExprKind::Tuple(_) => true,
        _ => false,
    }
}

/// Whether `e` is a choice whose branches end in constructors or locals in `data`.
fn chooses_with_data(e: &Expr, data: &[String]) -> bool {
    fn ends(tree: &Expr, data: &[String]) -> bool {
        match &tree.kind {
            ExprKind::Block(_, tail) => ends(tail, data),
            ExprKind::If(_, t, f) => ends(t, data) && ends(f, data),
            ExprKind::Match(_, arms) => {
                !arms.is_empty() && arms.iter().all(|a| ends(&a.body, data))
            }
            ExprKind::Local(l) => data.contains(l),
            _ => built(tree),
        }
    }
    chooses(e)
        || (matches!(
            e.kind,
            ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..)
        ) && ends(e, data))
}

/// Whether `name` is matched directly (`match name with ...`) anywhere in `e`.
fn matched_in_expr(e: &Expr, name: &str) -> bool {
    if let ExprKind::Match(scrutinee, _) = &e.kind
        && matches!(&scrutinee.kind, ExprKind::Local(l) if l == name)
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= matched_in_expr(c, name));
    found
}

fn matched_in_stmt(stmt: &Stmt, name: &str) -> bool {
    match stmt {
        Stmt::Let { value: v, .. }
        | Stmt::Var { value: v, .. }
        | Stmt::Assign(_, v)
        | Stmt::Expr(v)
        | Stmt::Fun { value: v, .. } => matched_in_expr(v, name),
    }
}

#[derive(Clone, Copy)]
enum SubstKind {
    None,
    Callable,
    CallbackRecord,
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

/// Replaces each `name.<label>` field read with the corresponding record field expression.
fn substitute_record_fields(e: &mut Expr, name: &str, fields: &mut HashMap<String, Expr>) {
    if let ExprKind::Field(rec, rf) = &e.kind
        && matches!(&rec.kind, ExprKind::Local(l) if l == name)
        && let Some(val) = fields.remove(&rf.label)
    {
        *e = val;
        return;
    }
    e.each_child_mut(&mut |c| substitute_record_fields(c, name, fields));
}

/// Inlines, in `e`, the applications of built-in functions that choose what
/// they give, where that spares an object: a function written where it is
/// passed and called once is called where it is written, a constructor
/// passed to be taken apart is taken apart, and a result taken apart at
/// once is never built. `data` is the locals in scope bound to data, or to
/// a choice between data. Whether anything changed.
pub fn shaped(
    e: &mut Expr,
    module: &str,
    own_shaped: &Candidates,
    foreign: &Foreign,
    fresh: &mut usize,
    data: &mut Vec<String>,
    preserve_types: bool,
) -> bool {
    let mut changed = false;
    if let ExprKind::Block(stmts, result) = &mut e.kind {
        let mark = data.len();
        for idx in 0..stmts.len() {
            let taken = match &stmts[idx] {
                Stmt::Let {
                    pat: Pat::Tuple(_) | Pat::Record(_) | Pat::Con(..),
                    ..
                } => true,
                Stmt::Let {
                    pat: Pat::Bind(name),
                    ..
                } => {
                    stmts[idx + 1..].iter().any(|s| matched_in_stmt(s, name))
                        || matched_in_expr(result, name)
                }
                _ => false,
            };
            match &mut stmts[idx] {
                Stmt::Let { pat, value: v, .. } => {
                    changed |= shaped(v, module, own_shaped, foreign, fresh, data, preserve_types);
                    if taken {
                        changed |= shape(
                            v,
                            module,
                            own_shaped,
                            foreign,
                            fresh,
                            data,
                            true,
                            preserve_types,
                        );
                    }
                    if let Pat::Bind(name) = pat
                        && (built(v) || chooses_with_data(v, data))
                    {
                        data.push(name.clone());
                    }
                }
                Stmt::Var { value: v, .. }
                | Stmt::Assign(_, v)
                | Stmt::Expr(v)
                | Stmt::Fun { value: v, .. } => {
                    changed |= shaped(v, module, own_shaped, foreign, fresh, data, preserve_types);
                }
            }
        }
        changed |= shaped(
            result,
            module,
            own_shaped,
            foreign,
            fresh,
            data,
            preserve_types,
        );
        data.truncate(mark);
        return changed;
    }
    e.each_child_mut(&mut |c| {
        changed |= shaped(c, module, own_shaped, foreign, fresh, data, preserve_types);
    });
    if let ExprKind::Match(scrutinee, _) = &mut e.kind {
        changed |= shape(
            scrutinee,
            module,
            own_shaped,
            foreign,
            fresh,
            data,
            true,
            preserve_types,
        );
    }
    changed
        | shape(
            e,
            module,
            own_shaped,
            foreign,
            fresh,
            data,
            false,
            preserve_types,
        )
}

/// Inlines the application `e` when it spares an object; `taken_apart`
/// tells that a `match` or destructuring `let` reads its result.
#[expect(clippy::too_many_arguments, reason = "internal optimizer pass")]
fn shape(
    e: &mut Expr,
    current_module: &str,
    own_shaped: &Candidates,
    foreign: &Foreign,
    fresh: &mut usize,
    data: &[String],
    taken_apart: bool,
    preserve_types: bool,
) -> bool {
    let Some((module, name, type_args, args, piped)) = applied_global(e) else {
        return false;
    };
    let is_own = module == current_module;
    let Some((type_params, params, mut body)) = (if is_own {
        own_shaped.get(name).cloned()
    } else {
        foreign.body(module, name, true)
    }) else {
        return false;
    };
    if args.len() != params.len() {
        return false;
    }
    // which arguments are functions (or callback records) their parameter calls once
    let called: Vec<SubstKind> = (params.iter().zip(&args))
        .map(|(p, a)| match &p.pat {
            Pat::Bind(x)
                if matches!(&a.kind, ExprKind::Lambda { .. } | ExprKind::Method { .. })
                    && called_once(&body, x) =>
            {
                SubstKind::Callable
            }
            Pat::Bind(x) if is_callback_record(&body, x, a) => SubstKind::CallbackRecord,
            _ => SubstKind::None,
        })
        .collect();
    // an argument that is data, or a choice between data, given to be taken apart
    let known = |a: &Expr| {
        built(a)
            || chooses_with_data(a, data)
            || matches!(&a.kind, ExprKind::Local(l) if data.contains(l))
    };
    let apart = (params.iter().zip(&args))
        .any(|(p, a)| matches!(&p.pat, Pat::Bind(x) if known(a) && takes_apart(&body, x)));
    // small non-matching built-in forwarding wrapper (e.g. `Option.product`) given known data
    let forwarding_wrapper = !is_own
        && size(&body) <= WRAPPER
        && plain(&body, false)
        && (params.iter().zip(&args)).any(|(p, a)| {
            matches!(&p.pat, Pat::Bind(x) if (known(a) || matches!(a.kind, ExprKind::Lambda { .. })) && body.uses(x) == 1)
        });
    let has_called = called.iter().any(|k| !matches!(k, SubstKind::None));
    let taken_result = taken_apart && (ends_in_data(&body) || (!is_own && ends_in_tuple(&body)));
    let should_inline = if is_own && !(foreign.builtin)(current_module) {
        apart || taken_result
    } else {
        has_called || apart || taken_result || forwarding_wrapper
    };
    if !should_inline {
        return false;
    }
    let type_args: Vec<TypeRef> = type_args.to_vec();
    let args: Vec<Expr> = args.into_iter().cloned().collect();
    if !is_own {
        respan(&mut body, e.span);
    }
    let (params, mut body) = prepare_lambda(&type_params, params, body, &type_args, e.span, fresh);
    let last = params.len() - 1;
    let mut stmts = Vec::new();
    for (i, ((p, a), kind)) in params.iter().zip(args).zip(called).enumerate() {
        match (&p.pat, kind) {
            // made where it is called: making a function shows nothing
            (Pat::Bind(x), SubstKind::Callable) => substitute(&mut body, x, &mut Some(a)),
            (Pat::Bind(x), SubstKind::CallbackRecord) => {
                if let ExprKind::Record(fields) = a.kind {
                    let mut map: HashMap<String, Expr> = fields.into_iter().collect();
                    substitute_record_fields(&mut body, x, &mut map);
                }
            }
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
