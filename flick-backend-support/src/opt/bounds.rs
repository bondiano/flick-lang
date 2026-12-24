//! A guard that is exactly the bounds check of a read is that read:
//! `if i >= 0 && i < List.length xs then … List.get_proven i xs … else e` is
//! `match List.get i xs with | Some x -> … x … | _ -> e`. The read that stays
//! is checked, so no unchecked operation appears.
//!
//! `i` and `xs` are immutable locals, so the guard and every read see the same
//! values, and nothing computes an index or a length, so nothing wraps. The
//! length may have a name, `let n = List.length xs`. A guard of any other form
//! keeps its reads as they are. A build that asks for telemetry gets each
//! function the pass changed as a [`BoundsRewrite`], which the reference model
//! checks without this module.

use std::collections::HashMap;
use std::mem;

use crate::Known;
use crate::ir::{Arm, BinOp, Expr, ExprKind, IrType, Lang, Lit, Pat, Stage, Stmt, TypeRef};
use crate::opt::fuse_list::some_ctor;

/// A body before and after [`fuse_guards`] rewrote guarded reads in it.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundsRewrite {
    pub module: String,
    pub before: Expr,
    pub after: Expr,
}

/// The index and the list a guard compares, by their names.
type Read = (String, String);

/// The lists whose length a local holds, by its name. A name is bound once in
/// a body, so it means the same wherever it is read.
type Lengths = HashMap<String, String>;

pub(super) fn fuse_guards(
    body: &mut Expr,
    fresh: &mut usize,
    lang: &Known<'_>,
    report: Option<(&str, &mut Vec<BoundsRewrite>)>,
) {
    if lang.get(Lang::ListGetProven).is_none() || lang.get(Lang::ListGet).is_none() {
        return;
    }
    let before = report.is_some().then(|| body.clone());
    let lengths = named_lengths(body, lang);
    let mut changed = false;
    body.walk_postorder_mut(&mut |e| {
        if let Some(read) = guarded(e, &lengths, lang) {
            changed |= fuse(e, &read, fresh, lang);
        }
    });
    if let (true, Some(before), Some((module, rewrites))) = (changed, before, report) {
        rewrites.push(BoundsRewrite {
            module: module.to_owned(),
            before,
            after: body.clone(),
        });
    }
}

fn named_lengths(body: &Expr, lang: &Known<'_>) -> Lengths {
    let mut lengths = Lengths::new();
    body.walk_preorder(&mut |e| {
        let ExprKind::Block(stmts, _) = &e.kind else {
            return;
        };
        for stmt in stmts {
            if let Stmt::Let { pat, value, .. } = stmt
                && let Pat::Bind(name) = pat
                && let Some(list) = length_of(value, lang)
            {
                lengths.insert(name.clone(), list.to_owned());
            }
        }
    });
    lengths
}

/// What an `if` reads safely in its first branch, where its condition is
/// `0 <= i && i < List.length xs`, either half first.
fn guarded(e: &Expr, lengths: &Lengths, lang: &Known<'_>) -> Option<Read> {
    let ExprKind::If(guard, ..) = &e.kind else {
        return None;
    };
    let ExprKind::Binary(BinOp::And, a, b) = &guard.kind else {
        return None;
    };
    let both = |low, high| {
        let index = at_least_zero(low)?;
        let (below, list) = below_length(high, lengths, lang)?;
        (index == below).then(|| (index.to_owned(), list.to_owned()))
    };
    both(a, b).or_else(|| both(b, a))
}

fn local(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Local(name) => Some(name),
        _ => None,
    }
}

fn at_least_zero(e: &Expr) -> Option<&str> {
    let (ExprKind::Binary(BinOp::Ge, high, low) | ExprKind::Binary(BinOp::Le, low, high)) = &e.kind
    else {
        return None;
    };
    matches!(low.kind, ExprKind::Lit(Lit::Int(0)))
        .then(|| local(high))
        .flatten()
}

fn below_length<'e>(
    e: &'e Expr,
    lengths: &'e Lengths,
    lang: &Known<'_>,
) -> Option<(&'e str, &'e str)> {
    let (ExprKind::Binary(BinOp::Lt, low, high) | ExprKind::Binary(BinOp::Gt, high, low)) = &e.kind
    else {
        return None;
    };
    let named = || lengths.get(local(high)?).map(String::as_str);
    Some((local(low)?, length_of(high, lang).or_else(named)?))
}

/// The local `xs` where `e` is `List.length xs`.
fn length_of<'e>(e: &'e Expr, lang: &Known<'_>) -> Option<&'e str> {
    let (head, args) = e.pure_spine();
    match (&head.kind, &args[..]) {
        (ExprKind::Global { module, name, .. }, [list])
            if lang.is(Lang::ListLength, module, name) =>
        {
            local(list)
        }
        _ => None,
    }
}

/// The type arguments and the type of `List.get_proven i xs`.
fn proven_read(e: &Expr, read: &Read, lang: &Known<'_>) -> Option<(Vec<TypeRef>, Option<TypeRef>)> {
    let (head, args) = e.pure_spine();
    match (&head.kind, &args[..]) {
        (
            ExprKind::Global {
                module,
                name,
                type_args,
            },
            [index, list],
        ) if lang.is(Lang::ListGetProven, module, name)
            && local(index) == Some(&read.0)
            && local(list) == Some(&read.1) =>
        {
            Some((type_args.clone(), e.ty.clone()))
        }
        _ => None,
    }
}

fn fuse(e: &mut Expr, read: &Read, fresh: &mut usize, lang: &Known<'_>) -> bool {
    let ExprKind::If(guard, yes, no) = &mut e.kind else {
        return false;
    };
    let element = format!("$read{}", *fresh + 1);
    let mut proven = None;
    yes.walk_postorder_mut(&mut |node| {
        if let Some(found) = proven_read(node, read, lang) {
            let ty = found.1.clone();
            proven = Some(found);
            *node = Expr::with_ty(ExprKind::Local(element.clone()), node.span, ty);
        }
    });
    let Some((type_args, ty)) = proven else {
        return false;
    };
    let (Some(some), Some((module, name)), Some(option)) = (
        some_ctor(lang, ty.as_ref()),
        lang.get(Lang::ListGet),
        lang.get(Lang::Option),
    ) else {
        unreachable!("the items of `Option` and `List`, which come with `List.get_proven`")
    };
    *fresh += 1;
    let span = guard.span;
    let get = ExprKind::Global {
        module: module.to_owned(),
        name: name.to_owned(),
        type_args,
    };
    let given = |func: Expr, arg: &str| {
        Expr::new(
            ExprKind::App {
                func: Box::new(func),
                arg: Box::new(Expr::new(ExprKind::Local(arg.to_owned()), span)),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
        )
    };
    let mut checked = given(given(Expr::new(get, span), &read.0), &read.1);
    checked.ty = ty.as_ref().map(|t| {
        TypeRef::new(IrType::Named {
            module: option.0.to_owned(),
            name: option.1.to_owned(),
            args: vec![t.clone()],
        })
    });
    let unit = || Expr::new(ExprKind::Lit(Lit::Unit), span);
    let arm = |pat, binder_types, body| Arm {
        pat,
        binder_types,
        guard: None,
        body,
    };
    let binder_types = ty.map_or_default(|t| vec![(element.clone(), t)]);
    let arms = vec![
        arm(
            Pat::Con(some, vec![Pat::Bind(element)]),
            binder_types,
            mem::replace(&mut **yes, unit()),
        ),
        arm(Pat::Wild, Vec::new(), mem::replace(&mut **no, unit())),
    ];
    e.kind = ExprKind::Match(Box::new(checked), arms);
    true
}
