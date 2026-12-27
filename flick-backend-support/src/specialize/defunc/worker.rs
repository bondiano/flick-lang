//! Higher-order worker specialization (including tail-recursive loops) for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::TypeRef;

use super::emit_hoist::build_direct_call_expr;
use super::lift::{LiftedMember, make_spec_param};
use super::rewrite::RewriteCtx;
use super::strip_lift;
use super::walk::{
    build_fun_ty, rep_type, split_fun_ty, unwrap_app, visit_children_mut_unshadowed,
};
use crate::specialize::{DefMode, SpecExpr, SpecExprKind, SpecializedDef, SymbolId, ValueRep};

pub(super) fn specialize_workers(
    site_id: usize,
    worker_calls: &[SymbolId],
    lifted: &[LiftedMember],
    ctx: &mut RewriteCtx<'_>,
    extra_lifted: &mut usize,
) -> BTreeMap<(SymbolId, usize), (SymbolId, usize)> {
    let mut map = BTreeMap::new();
    let unique_workers: BTreeSet<SymbolId> = worker_calls.iter().cloned().collect();
    for worker_sym in unique_workers {
        let Some(worker) = ctx
            .summaries
            .defs
            .get(&worker_sym)
            .and_then(|s| s.worker_def.as_ref())
        else {
            continue;
        };
        let SpecExprKind::Lambda { params, body } = &worker.def.body.kind else {
            continue;
        };
        let (w_ptys, w_ret) = worker
            .def
            .ty
            .as_ref()
            .map_or((Vec::new(), None), |t| split_fun_ty(t, params.len()));
        for (m_idx, mem) in lifted.iter().enumerate() {
            let spec_sym = ctx.alloc_symbol(&format!("w{site_id}_{m_idx}"));
            let mut new_params = Vec::with_capacity(mem.captures.len() + params.len() - 1);
            let mut new_ptys = Vec::with_capacity(mem.captures.len() + params.len() - 1);
            let mut cap_arg_names = Vec::with_capacity(mem.captures.len());
            for (c_idx, cap) in mem.captures.iter().enumerate() {
                let cname = format!("__df_wcap_{c_idx}");
                new_params.push(make_spec_param(cname.clone(), cap.rep.clone()));
                new_ptys.push(cap.ty.clone());
                cap_arg_names.push((cname, cap.ty.clone(), cap.rep.clone()));
            }
            for (p_idx, p) in params.iter().enumerate() {
                if p_idx == worker.fn_param_idx {
                    continue;
                }
                new_params.push(p.clone());
                let pt = rep_type(&p.rep)
                    .or_else(|| w_ptys.get(p_idx).cloned())
                    .unwrap_or_else(|| ctx.config.lang_types.int_ty.clone());
                new_ptys.push(pt);
            }
            let mut new_body = (**body).clone();
            rewrite_worker_body(
                &mut new_body,
                &worker_sym,
                &spec_sym,
                worker.fn_param_idx,
                &worker.fn_param_name,
                worker.fn_arity,
                &mem.target,
                &cap_arg_names,
            );
            let ret_ty = body
                .ty
                .clone()
                .or_else(|| w_ret.clone())
                .unwrap_or_else(|| ctx.config.lang_types.int_ty.clone());
            let full_ty = build_fun_ty(&new_ptys, ret_ty);
            let lam = SpecExpr {
                kind: SpecExprKind::Lambda {
                    params: new_params,
                    body: Box::new(new_body),
                },
                span: worker.def.span,
                ty: Some(full_ty.clone()),
                rep: ValueRep::Unboxed(full_ty.clone()),
            };
            ctx.new_defs.insert(
                spec_sym.clone(),
                SpecializedDef {
                    symbol: spec_sym.clone(),
                    source: (
                        ctx.source_module.to_owned(),
                        format!("{}$defunc_w{site_id}_{m_idx}", ctx.source_name),
                    ),
                    mode: DefMode::Specialized,
                    direct_method: None,
                    type_args: Vec::new(),
                    runtime_dicts: Vec::new(),
                    ty: Some(full_ty.clone()),
                    inline: worker.def.inline,
                    optimize: worker.def.optimize,
                    rep: ValueRep::Unboxed(full_ty),
                    ownership: None,
                    body: lam,
                    span: worker.def.span,
                },
            );
            *extra_lifted += 1;
            map.insert((worker_sym.clone(), m_idx), (spec_sym, worker.fn_param_idx));
        }
    }
    map
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites fn_param calls and self-recursion in a specialized worker body"
)]
fn rewrite_worker_body(
    expr: &mut SpecExpr,
    orig_worker: &SymbolId,
    spec_worker: &SymbolId,
    fn_param_idx: usize,
    fn_param_name: &str,
    fn_arity: usize,
    callee_sym: &SymbolId,
    cap_args: &[(String, TypeRef, ValueRep)],
) {
    if let SpecExprKind::App { .. } = &expr.kind {
        let (head, args_ref) = unwrap_app(expr);
        let is_fn_call = matches!(&strip_lift(head).kind, SpecExprKind::Local(n) if n == fn_param_name)
            && args_ref.len() == fn_arity;
        let is_self_rec = matches!(
            &strip_lift(head).kind,
            SpecExprKind::CallDirect { target, dicts } if target == orig_worker && dicts.is_empty()
        ) && args_ref.get(fn_param_idx).is_some_and(
            |a| matches!(&strip_lift(a).kind, SpecExprKind::Local(n) if n == fn_param_name),
        );
        if is_fn_call || is_self_rec {
            let mut owned_args: Vec<SpecExpr> = args_ref
                .into_iter()
                .enumerate()
                .filter(|(i, _)| !is_self_rec || *i != fn_param_idx)
                .map(|(_, a)| a.clone())
                .collect();
            for a in &mut owned_args {
                rewrite_worker_body(
                    a,
                    orig_worker,
                    spec_worker,
                    fn_param_idx,
                    fn_param_name,
                    fn_arity,
                    callee_sym,
                    cap_args,
                );
            }
            let target = if is_self_rec { spec_worker } else { callee_sym };
            *expr = build_direct_call_expr(
                target,
                cap_args,
                owned_args,
                expr.span,
                expr.ty.as_ref(),
                &expr.rep,
            );
            return;
        }
    }
    visit_children_mut_unshadowed(expr, Some(fn_param_name), &mut |child| {
        rewrite_worker_body(
            child,
            orig_worker,
            spec_worker,
            fn_param_idx,
            fn_param_name,
            fn_arity,
            callee_sym,
            cap_args,
        );
    });
}
