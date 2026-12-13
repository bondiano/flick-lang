//! Helper routines for cost-guided trial substitution and argument inference.

use std::collections::BTreeMap;

use crate::ir::{Expr, ExprKind};
use flick_ir::TypeRef;

use super::candidates::CostCallee;
use crate::opt::types::match_type;

pub(super) fn record_fields_read_at_most_once(body: &Expr, name: &str) -> bool {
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
    ok
}

pub(super) fn subst_local(e: &mut Expr, name: &str, replacement: &Expr) {
    if matches!(&e.kind, ExprKind::Local(l) if l == name) {
        *e = replacement.clone();
        return;
    }
    e.each_child_mut(&mut |c| subst_local(c, name, replacement));
}

pub(super) fn infer_type_args(
    callee: &CostCallee,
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
