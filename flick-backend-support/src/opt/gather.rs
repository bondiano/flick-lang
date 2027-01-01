//! Compose the literal indices of two nested calls of the same gather.
//! The inner result has exactly one consumer. The source expression stays
//! in place and runs once. Only total, checked reads of a list of Int can
//! be skipped or repeated, and an out-of-range source read keeps its default.

use std::collections::HashSet;
use std::mem;

use crate::Known;
use crate::ir::{Expr, ExprKind, Item, ItemKind, Lang, Lit, Module, Param, Pat, Stage};
use flick_ir::InlineHint;

pub(super) fn compose(module: &mut Module, lang: &Known<'_>) {
    let helpers: HashSet<_> = module
        .items
        .iter()
        .filter_map(|item| helper(item, lang))
        .collect();
    if helpers.is_empty() {
        return;
    }
    for item in &mut module.items {
        for body in super::bodies(item) {
            body.walk_postorder_mut(&mut |node| {
                let _ = compose_pair(node, &module.name, &helpers);
            });
        }
    }
}

/// Recognize only `fun xs indices -> List.map (fun i ->
/// Option.with_default <Int> (List.at i xs)) indices`, before inlining.
fn helper(item: &Item, lang: &Known<'_>) -> Option<String> {
    let ItemKind::Value {
        name,
        dicts,
        type_params,
        body,
        inline,
        ..
    } = &item.kind
    else {
        return None;
    };
    if !item.allows_optimization()
        || *inline == Some(InlineHint::Never)
        || !dicts.is_empty()
        || !type_params.is_empty()
    {
        return None;
    }
    let ExprKind::Lambda { params, body } = &body.kind else {
        return None;
    };
    let [xs, indices] = params.as_slice() else {
        return None;
    };
    let (xs, indices) = (binder(xs)?, binder(indices)?);
    let (map, args) = body.pure_spine();
    let [callback, list] = args.as_slice() else {
        return None;
    };
    if !role(map, Lang::ListMap, lang) || local(list)? != indices {
        return None;
    }
    let ExprKind::Lambda { params, body } = &callback.kind else {
        return None;
    };
    let [index] = params.as_slice() else {
        return None;
    };
    let index = binder(index)?;
    let (default, args) = body.pure_spine();
    let [fallback, read] = args.as_slice() else {
        return None;
    };
    let (option, _) = lang.get(Lang::OptionBind)?;
    if !matches!(&default.kind, ExprKind::Global { module, name, .. }
        if module == option && name == "with_default")
        || !matches!(fallback.kind, ExprKind::Lit(Lit::Int(_)))
    {
        return None;
    }
    let (at, args) = read.pure_spine();
    let [i, source] = args.as_slice() else {
        return None;
    };
    (role(at, Lang::ListGet, lang) && local(i)? == index && local(source)? == xs)
        .then(|| name.clone())
}

fn role(e: &Expr, role: Lang, lang: &Known<'_>) -> bool {
    matches!(&e.kind, ExprKind::Global { module, name, .. } if lang.is(role, module, name))
}

fn binder(p: &Param) -> Option<&str> {
    match &p.pat {
        Pat::Bind(name) if p.stage == Stage::Pure => Some(name),
        _ => None,
    }
}

fn local(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Local(name) => Some(name),
        _ => None,
    }
}

fn call<'a>(e: &'a mut Expr, owner: &str) -> Option<(&'a str, &'a mut Expr, &'a mut [Expr])> {
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: false,
    } = &mut e.kind
    else {
        return None;
    };
    let ExprKind::List(indices) = &mut arg.kind else {
        return None;
    };
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: false,
    } = &mut func.kind
    else {
        return None;
    };
    let ExprKind::Global { module, name, .. } = &func.kind else {
        return None;
    };
    (module == owner).then_some((name, arg, indices))
}

fn index(e: &Expr) -> Option<usize> {
    match e.kind {
        ExprKind::Lit(Lit::Int(i)) => usize::try_from(i).ok(),
        _ => None,
    }
}

fn compose_pair(e: &mut Expr, owner: &str, helpers: &HashSet<String>) -> Option<()> {
    let (outer, inner, p) = call(e, owner)?;
    let (helper, source, q) = call(inner, owner)?;
    if helper != outer || !helpers.contains(helper) || !q.iter().all(|i| index(i).is_some()) {
        return None;
    }
    // Check *all* outer indices before changing any. Out-of-bounds there
    // means the outer fallback, not an arbitrary index into the source.
    for i in &*p {
        q.get(index(i)?)?;
    }
    for i in p {
        i.kind = q[index(i).expect("checked above")].kind.clone();
    }
    *inner = mem::replace(source, Expr::new(ExprKind::Lit(Lit::Unit), source.span));
    Some(())
}
