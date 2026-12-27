//! Helper lifting and outer-capture snapshotting for [`super`].

use std::collections::BTreeMap;

use flick_ir::{InlineHint, Span, Stage, TypeRef};

use super::analyze::{CaptureVar, FamilyMember, MemberKind};
use super::rewrite::RewriteCtx;
use super::walk::{build_fun_ty, rep_type, split_fun_ty};
use crate::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, SpecializedDef, SymbolId,
    ValueRep,
};

#[derive(Debug, Clone)]
pub(super) struct LiftedMember {
    pub(super) target: SymbolId,
    pub(super) captures: Vec<CaptureVar>,
    pub(super) partial_binds: Vec<(String, SpecExpr, TypeRef, ValueRep)>,
    pub(super) ret_ty: Option<TypeRef>,
}

pub(super) fn lift_family_members(
    site_id: usize,
    members: &[FamilyMember],
    ctx: &mut RewriteCtx<'_>,
) -> (Vec<LiftedMember>, usize) {
    let mut out = Vec::with_capacity(members.len());
    let mut lifted_count = 0usize;
    for (m_idx, member) in members.iter().enumerate() {
        match &member.kind {
            MemberKind::DirectRef {
                target,
                partial_args,
                ret_ty,
            } => out.push(LiftedMember {
                target: target.clone(),
                captures: member.captures.clone(),
                partial_binds: partial_args.clone(),
                ret_ty: ret_ty.clone(),
            }),
            MemberKind::Lambda {
                params,
                body,
                whole_ty,
                ret_ty,
                span,
            } => {
                let sym = ctx.alloc_symbol(&format!("{site_id}_{m_idx}"));
                let mut all_params = Vec::with_capacity(member.captures.len() + params.len());
                let mut all_param_tys = Vec::with_capacity(member.captures.len() + params.len());
                for cap in &member.captures {
                    all_params.push(make_spec_param(cap.name.clone(), cap.rep.clone()));
                    all_param_tys.push(cap.ty.clone());
                }
                let (lam_ptys, lam_ret) = whole_ty
                    .as_ref()
                    .map_or((Vec::new(), None), |t| split_fun_ty(t, params.len()));
                for (pidx, p) in params.iter().enumerate() {
                    all_params.push(p.clone());
                    let pt = rep_type(&p.rep)
                        .or_else(|| lam_ptys.get(pidx).cloned())
                        .unwrap_or_else(|| ctx.config.lang_types.int_ty.clone());
                    all_param_tys.push(pt);
                }
                let final_ret_ty = ret_ty
                    .clone()
                    .or(lam_ret)
                    .unwrap_or_else(|| ctx.config.lang_types.int_ty.clone());
                let full_fn_ty = build_fun_ty(&all_param_tys, final_ret_ty.clone());
                let lam_expr = SpecExpr {
                    kind: SpecExprKind::Lambda {
                        params: all_params,
                        body: body.clone(),
                    },
                    span: *span,
                    ty: Some(full_fn_ty.clone()),
                    rep: ValueRep::Unboxed(full_fn_ty.clone()),
                };
                ctx.new_defs.insert(
                    sym.clone(),
                    SpecializedDef {
                        symbol: sym.clone(),
                        source: (
                            ctx.source_module.to_owned(),
                            format!("{}$defunc_{site_id}_{m_idx}", ctx.source_name),
                        ),
                        mode: DefMode::Specialized,
                        direct_method: None,
                        type_args: Vec::new(),
                        runtime_dicts: Vec::new(),
                        ty: Some(full_fn_ty.clone()),
                        inline: Some(InlineHint::Prefer),
                        optimize: None,
                        rep: ValueRep::Unboxed(full_fn_ty),
                        ownership: None,
                        body: lam_expr,
                        span: *span,
                    },
                );
                lifted_count += 1;
                out.push(LiftedMember {
                    target: sym,
                    captures: member.captures.clone(),
                    partial_binds: Vec::new(),
                    ret_ty: Some(final_ret_ty),
                });
            }
        }
    }
    (out, lifted_count)
}

pub(super) fn snapshot_outer_captures(
    site_id: usize,
    members: &[FamilyMember],
    span: Span,
) -> (Vec<SpecStmt>, BTreeMap<String, String>) {
    let mut map = BTreeMap::new();
    let mut stmts = Vec::new();
    for mem in members {
        for cap in &mem.captures {
            if cap.branch_local || map.contains_key(&cap.name) {
                continue;
            }
            let snap = format!("__df_ocap_{site_id}_{}", map.len());
            stmts.push(SpecStmt::Let {
                pat: SpecPat::Bind(snap.clone()),
                binder_reps: vec![(snap.clone(), cap.rep.clone())],
                value: SpecExpr {
                    kind: SpecExprKind::Local(cap.name.clone()),
                    span,
                    ty: Some(cap.ty.clone()),
                    rep: cap.rep.clone(),
                },
            });
            map.insert(cap.name.clone(), snap);
        }
    }
    (stmts, map)
}

pub(super) fn make_spec_param(name: String, rep: ValueRep) -> SpecParam {
    SpecParam {
        #[cfg(feature = "perceus")]
        boxed_ty: None,
        pat: SpecPat::Bind(name.clone()),
        stage: Stage::Pure,
        rep: rep.clone(),
        binder_reps: vec![(name, rep)],
    }
}
