//! Helper routines for trial substitution and type-argument inference.

use std::collections::BTreeMap;

use crate::ir::{Expr, ExprKind};
use flick_ir::{Dict, TypeRef};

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
