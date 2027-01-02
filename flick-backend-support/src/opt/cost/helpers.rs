//! Helper routines for trial substitution and type-argument inference.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ir::{Expr, ExprKind, Item, ItemKind, Lit, Param, Pat, Stmt};
use flick_ir::{Dict, TypeRef};

use super::LocalBinding;
use super::candidates::Callee;
use super::shape_signal::record_fields_read_at_most_once;
use crate::opt::inline::{reads_mutable_var, used_in_deferred};
use crate::opt::types::match_type;

pub(super) fn subst_local(e: &mut Expr, name: &str, replacement: &Expr) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if matches!(&cur.kind, ExprKind::Local(l) if l == name) {
            *cur = replacement.clone();
            continue;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

pub(super) fn infer_type_args(
    callee: &Callee,
    args: &[&Expr],
    result_ty: Option<&TypeRef>,
) -> Vec<TypeRef> {
    let mut matched = BTreeMap::new();
    for (param, arg) in callee.params.iter().zip(args) {
        if let (Some(pt), Some(at)) = (&param.ty, &arg.ty) {
            match_type(pt, at, &mut matched);
        }
    }
    if let (Some(bt), Some(rt)) = (&callee.body.ty, result_ty) {
        match_type(bt, rt, &mut matched);
    }
    callee
        .type_params
        .iter()
        .filter_map(|tp| matched.get(tp).cloned())
        .collect()
}

pub(super) fn can_subst_callable_arg(body: &Expr, param: &str, arg: &Expr) -> bool {
    if reads_mutable_var(arg) {
        return false;
    }
    match &arg.kind {
        ExprKind::Lambda { .. } => body.uses(param) <= 1 && !used_in_deferred(body, param),
        ExprKind::Record(fields)
            if !fields.is_empty()
                && fields
                    .iter()
                    .all(|(_, v)| matches!(v.kind, ExprKind::Lambda { .. })) =>
        {
            !used_in_deferred(body, param) && record_fields_read_at_most_once(body, param).is_some()
        }
        _ => false,
    }
}

pub(super) fn dict_is_pure(dict: &Dict, given_uses: usize) -> bool {
    match dict {
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            (args.is_empty() || given_uses <= 1) && args.iter().all(|a| dict_is_pure(a, given_uses))
        }
        Dict::Super { dict, .. } => dict_is_pure(dict, given_uses),
        Dict::Lambda { .. } => given_uses <= 1,
        Dict::Apply { func, args } => {
            given_uses <= 1
                && dict_is_pure(func, given_uses)
                && args.iter().all(|a| dict_is_pure(a, given_uses))
        }
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Primitive { .. }
        | Dict::Site { .. } => true,
        Dict::Error => false,
    }
}

pub(super) fn count_given_uses(e: &Expr, param: &str) -> usize {
    fn in_dict(d: &Dict, param: &str) -> usize {
        match d {
            Dict::Given(g) => usize::from(g == param),
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().map(|a| in_dict(a, param)).sum()
            }
            Dict::Super { dict, .. } => in_dict(dict, param),
            Dict::Lambda { params, body } => {
                if params.iter().any(|p| p == param) {
                    0
                } else {
                    in_dict(body, param)
                }
            }
            Dict::Apply { func, args } => {
                in_dict(func, param) + args.iter().map(|a| in_dict(a, param)).sum::<usize>()
            }
            _ => 0,
        }
    }
    let mut n = 0;
    e.walk_preorder(&mut |node| {
        n += match &node.kind {
            ExprKind::Method { dict, .. } => in_dict(dict, param),
            ExprKind::Dicts(_, dicts) => dicts.iter().map(|d| in_dict(d, param)).sum(),
            _ => 0,
        };
    });
    n
}

pub(super) fn item_refs<'a>(item: &'a Item, module: &str, out: &mut HashMap<&'a str, usize>) {
    match &item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            count_refs(body, module, out);
        }
        ItemKind::Instance { methods, .. } => {
            for (_, m) in methods {
                count_refs(m, module, out);
            }
        }
        _ => {}
    }
}

fn count_refs<'a>(e: &'a Expr, module: &str, out: &mut HashMap<&'a str, usize>) {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
        {
            *out.entry(name.as_str()).or_default() += 1;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
}

pub(super) fn module_call_edges<'a>(
    module_name: &str,
    items: &'a [Item],
) -> HashMap<&'a str, Vec<&'a str>> {
    let mut edges: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    for item in items {
        if let ItemKind::Value { name, body, .. } = &item.kind {
            let mut callees = Vec::new();
            collect_own_callees(body, module_name, &mut callees);
            edges.insert(name.as_str(), callees);
        }
    }
    edges
}

pub(super) fn collect_own_callees<'a>(e: &'a Expr, module: &str, out: &mut Vec<&'a str>) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Global {
            module: m, name, ..
        } = &cur.kind
            && m == module
            && !out.contains(&name.as_str())
        {
            out.push(name.as_str());
        }
        cur.each_child(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

pub(super) fn reaches_self(start: &str, edges: &HashMap<&str, Vec<&str>>) -> bool {
    let mut visited = HashSet::new();
    let mut stack: Vec<&str> = edges.get(start).cloned().unwrap_or_default();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur)
            && let Some(next) = edges.get(cur)
        {
            stack.extend(next.iter().copied());
        }
    }
    false
}

pub(super) fn dicts_cross_module_safe(e: &Expr, owner_module: &str) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        let mut ok = true;
        let mut check_dict = |d: &Dict| {
            d.each_global(&mut |is_instance, m, _| {
                if !is_instance && m == owner_module {
                    ok = false;
                }
            });
        };
        match &cur.kind {
            ExprKind::Method { dict, .. } => check_dict(dict),
            ExprKind::Dicts(_, dicts) => dicts.iter().for_each(&mut check_dict),
            _ => {}
        }
        if !ok {
            return false;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    true
}

pub(super) fn push_param_bindings<'a>(
    param: &'a Param,
    is_top: bool,
    out: &mut Vec<(&'a str, LocalBinding<'a>)>,
) {
    let mut names = Vec::new();
    param.pat.binders(&mut names);
    for name in names {
        let ty = param.binder_type(name).or(param.ty.as_ref());
        let binding = if is_top && matches!(param.pat, Pat::Bind(_)) {
            LocalBinding::TopParam(ty)
        } else {
            LocalBinding::ErasedParam(ty)
        };
        out.push((name, binding));
    }
}

pub(super) fn push_stmt_bindings<'a>(stmt: &'a Stmt, out: &mut Vec<(&'a str, LocalBinding<'a>)>) {
    match stmt {
        Stmt::Let {
            pat: Pat::Bind(name),
            binder_types,
            value,
        } => {
            let ty = binder_types
                .iter()
                .find_map(|(n, t)| (n == name).then_some(t))
                .or(value.ty.as_ref());
            out.push((name.as_str(), LocalBinding::Let { ty, value }));
        }
        Stmt::Let {
            pat,
            binder_types,
            value,
        } => push_pat_bindings(pat, binder_types, value, out),
        Stmt::Var { name, ty, value } => {
            out.push((
                name.as_str(),
                LocalBinding::Var {
                    ty: ty.as_ref(),
                    value,
                },
            ));
        }
        Stmt::Fun { name, ty, .. } => {
            out.push((name.as_str(), LocalBinding::ErasedParam(ty.as_ref())));
        }
        Stmt::Assign(..) | Stmt::Expr(_) => {}
    }
}

pub(super) fn push_pat_bindings<'a>(
    pat: &'a Pat,
    binder_types: &'a [(String, TypeRef)],
    scrutinee: &'a Expr,
    out: &mut Vec<(&'a str, LocalBinding<'a>)>,
) {
    if matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit)) {
        return;
    }
    let mut names = Vec::new();
    pat.binders(&mut names);
    for name in names {
        let binder_ty = binder_types
            .iter()
            .find_map(|(n, t)| (n == name).then_some(t));
        out.push((
            name,
            LocalBinding::Pattern {
                scrutinee,
                pat,
                binder_ty,
            },
        ));
    }
}
