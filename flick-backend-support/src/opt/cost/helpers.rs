//! Helper routines for trial substitution and type-argument inference.

use std::collections::BTreeMap;

use crate::ir::{Expr, ExprKind};
use flick_ir::TypeRef;

use super::candidates::Callee;
use crate::opt::types::match_type;

pub(super) fn subst_local(e: &mut Expr, name: &str, replacement: &Expr) {
    if matches!(&e.kind, ExprKind::Local(l) if l == name) {
        *e = replacement.clone();
        return;
    }
    e.each_child_mut(&mut |c| subst_local(c, name, replacement));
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
