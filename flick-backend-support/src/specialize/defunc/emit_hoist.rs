//! Dispatch-once continuation sinking and direct-call rewriting for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Span, Stage, TypeRef};

use super::analyze::FamilyTree;
use super::lift::LiftedMember;
use super::strip_lift;
use super::walk::{collect_pat_binders, unwrap_app, visit_children_mut_unshadowed};
use crate::specialize::{SpecArm, SpecExpr, SpecExprKind, SpecPat, SpecStmt, SymbolId, ValueRep};

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "sinks continuation into each leaf of a closure-family decision tree"
)]
pub(super) fn emit_dispatch_once_tree(
    tree: &FamilyTree,
    name: &str,
    arity: usize,
    site_id: usize,
    lifted: &[LiftedMember],
    outer_map: &BTreeMap<String, String>,
    worker_specs: &BTreeMap<(SymbolId, usize), (SymbolId, usize)>,
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
    res_ty: Option<TypeRef>,
    res_rep: ValueRep,
) -> SpecExpr {
    match tree {
        FamilyTree::BranchIf {
            cond,
            then_br,
            else_br,
            span,
        } => {
            let t = emit_dispatch_once_tree(
                then_br,
                name,
                arity,
                site_id,
                lifted,
                outer_map,
                worker_specs,
                rest_stmts,
                tail,
                res_ty.clone(),
                res_rep.clone(),
            );
            let e = emit_dispatch_once_tree(
                else_br,
                name,
                arity,
                site_id,
                lifted,
                outer_map,
                worker_specs,
                rest_stmts,
                tail,
                res_ty.clone(),
                res_rep.clone(),
            );
            SpecExpr {
                kind: SpecExprKind::If(Box::new(cond.clone()), Box::new(t), Box::new(e)),
                span: *span,
                ty: res_ty,
                rep: res_rep,
            }
        }
        FamilyTree::BranchMatch { scrut, arms, span } => {
            let out_arms = arms
                .iter()
                .map(|arm| SpecArm {
                    pat: arm.pat.clone(),
                    binder_reps: arm.binder_reps.clone(),
                    guard: arm.guard.clone(),
                    body: emit_dispatch_once_tree(
                        &arm.body,
                        name,
                        arity,
                        site_id,
                        lifted,
                        outer_map,
                        worker_specs,
                        rest_stmts,
                        tail,
                        res_ty.clone(),
                        res_rep.clone(),
                    ),
                })
                .collect();
            SpecExpr {
                kind: SpecExprKind::Match(Box::new(scrut.clone()), out_arms),
                span: *span,
                ty: res_ty,
                rep: res_rep,
            }
        }
        FamilyTree::SetupBlock { stmts, inner, span } => {
            let sub = emit_dispatch_once_tree(
                inner,
                name,
                arity,
                site_id,
                lifted,
                outer_map,
                worker_specs,
                rest_stmts,
                tail,
                res_ty.clone(),
                res_rep.clone(),
            );
            SpecExpr {
                kind: SpecExprKind::Block(stmts.clone(), Box::new(sub)),
                span: *span,
                ty: res_ty,
                rep: res_rep,
            }
        }
        FamilyTree::Leaf(m_idx) => {
            let mem = &lifted[*m_idx];
            let mut stmts = Vec::new();
            let mut cap_args = Vec::with_capacity(mem.captures.len());
            for (c_idx, cap) in mem.captures.iter().enumerate() {
                if cap.branch_local {
                    let fresh = format!("__df_lcap_{site_id}_{m_idx}_{c_idx}");
                    let val_expr = mem
                        .partial_binds
                        .iter()
                        .find(|(n, _, _, _)| n == &cap.name)
                        .map_or_else(
                            || SpecExpr {
                                kind: SpecExprKind::Local(cap.name.clone()),
                                span: tail.span,
                                ty: Some(cap.ty.clone()),
                                rep: cap.rep.clone(),
                            },
                            |(_, arg_expr, _, _)| arg_expr.clone(),
                        );
                    stmts.push(SpecStmt::Let {
                        pat: SpecPat::Bind(fresh.clone()),
                        binder_reps: vec![(fresh.clone(), cap.rep.clone())],
                        value: val_expr,
                    });
                    cap_args.push((fresh, cap.ty.clone(), cap.rep.clone()));
                } else {
                    let snap = outer_map
                        .get(&cap.name)
                        .cloned()
                        .unwrap_or_else(|| cap.name.clone());
                    cap_args.push((snap, cap.ty.clone(), cap.rep.clone()));
                }
            }
            let mut cloned_rest: Vec<SpecStmt> = rest_stmts.to_vec();
            let mut cloned_tail = tail.clone();
            rewrite_direct_calls_in_block(
                &mut cloned_rest,
                &mut cloned_tail,
                name,
                arity,
                *m_idx,
                &mem.target,
                &cap_args,
                worker_specs,
            );
            stmts.extend(cloned_rest);
            if stmts.is_empty() {
                cloned_tail
            } else {
                SpecExpr {
                    kind: SpecExprKind::Block(stmts, Box::new(cloned_tail)),
                    span: tail.span,
                    ty: res_ty,
                    rep: res_rep,
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites calls to `name` in block with known single member or specialized worker"
)]
fn rewrite_direct_calls_in_block(
    stmts: &mut [SpecStmt],
    tail: &mut SpecExpr,
    name: &str,
    arity: usize,
    member_idx: usize,
    callee_sym: &SymbolId,
    cap_args: &[(String, TypeRef, ValueRep)],
    worker_specs: &BTreeMap<(SymbolId, usize), (SymbolId, usize)>,
) {
    for stmt in stmts.iter_mut() {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                rewrite_direct_calls_in_expr(
                    value,
                    name,
                    arity,
                    member_idx,
                    callee_sym,
                    cap_args,
                    worker_specs,
                );
                let mut b = BTreeSet::new();
                collect_pat_binders(pat, &mut b);
                if b.contains(name) {
                    return;
                }
            }
            SpecStmt::Var {
                name: vn, value, ..
            } => {
                rewrite_direct_calls_in_expr(
                    value,
                    name,
                    arity,
                    member_idx,
                    callee_sym,
                    cap_args,
                    worker_specs,
                );
                if vn == name {
                    return;
                }
            }
            SpecStmt::Assign(_, v) | SpecStmt::Expr(v) => rewrite_direct_calls_in_expr(
                v,
                name,
                arity,
                member_idx,
                callee_sym,
                cap_args,
                worker_specs,
            ),
            SpecStmt::Fun {
                name: fn_n,
                rec,
                value,
                ..
            } => {
                if *rec && fn_n == name {
                    return;
                }
                rewrite_direct_calls_in_expr(
                    value,
                    name,
                    arity,
                    member_idx,
                    callee_sym,
                    cap_args,
                    worker_specs,
                );
                if fn_n == name {
                    return;
                }
            }
        }
    }
    rewrite_direct_calls_in_expr(
        tail,
        name,
        arity,
        member_idx,
        callee_sym,
        cap_args,
        worker_specs,
    );
}

fn rewrite_direct_calls_in_expr(
    expr: &mut SpecExpr,
    name: &str,
    arity: usize,
    member_idx: usize,
    callee_sym: &SymbolId,
    cap_args: &[(String, TypeRef, ValueRep)],
    worker_specs: &BTreeMap<(SymbolId, usize), (SymbolId, usize)>,
) {
    if let SpecExprKind::App { .. } = &expr.kind {
        let (head, args_ref) = unwrap_app(expr);
        if matches!(&strip_lift(head).kind, SpecExprKind::Local(n) if n == name)
            && args_ref.len() == arity
        {
            let mut args: Vec<SpecExpr> = args_ref.into_iter().cloned().collect();
            for a in &mut args {
                rewrite_direct_calls_in_expr(
                    a,
                    name,
                    arity,
                    member_idx,
                    callee_sym,
                    cap_args,
                    worker_specs,
                );
            }
            *expr = build_direct_call_expr(
                callee_sym,
                cap_args,
                args,
                expr.span,
                expr.ty.as_ref(),
                &expr.rep,
            );
            return;
        }
        if let SpecExprKind::CallDirect { target, dicts } = &strip_lift(head).kind
            && dicts.is_empty()
            && let Some((spec_worker, fn_param_idx)) =
                worker_specs.get(&(target.clone(), member_idx))
        {
            let mut args: Vec<SpecExpr> = args_ref
                .into_iter()
                .enumerate()
                .filter(|(i, _)| *i != *fn_param_idx)
                .map(|(_, a)| a.clone())
                .collect();
            for a in &mut args {
                rewrite_direct_calls_in_expr(
                    a,
                    name,
                    arity,
                    member_idx,
                    callee_sym,
                    cap_args,
                    worker_specs,
                );
            }
            *expr = build_direct_call_expr(
                spec_worker,
                cap_args,
                args,
                expr.span,
                expr.ty.as_ref(),
                &expr.rep,
            );
            return;
        }
    }
    visit_children_mut_unshadowed(expr, Some(name), &mut |child| {
        rewrite_direct_calls_in_expr(
            child,
            name,
            arity,
            member_idx,
            callee_sym,
            cap_args,
            worker_specs,
        );
    });
}

pub(super) fn build_direct_call_expr(
    target: &SymbolId,
    cap_args: &[(String, TypeRef, ValueRep)],
    call_args: Vec<SpecExpr>,
    span: Span,
    res_ty: Option<&TypeRef>,
    res_rep: &ValueRep,
) -> SpecExpr {
    let mut all_args = Vec::with_capacity(cap_args.len() + call_args.len());
    for (cname, cty, crep) in cap_args {
        all_args.push(SpecExpr {
            kind: SpecExprKind::Local(cname.clone()),
            span,
            ty: Some(cty.clone()),
            rep: crep.clone(),
        });
    }
    all_args.extend(call_args);

    let mut cur = SpecExpr {
        kind: SpecExprKind::CallDirect {
            target: target.clone(),
            dicts: Vec::new(),
        },
        span,
        ty: None,
        rep: ValueRep::Boxed,
    };
    let last_idx = all_args.len().saturating_sub(1);
    for (i, arg) in all_args.into_iter().enumerate() {
        let is_last = i == last_idx;
        cur = SpecExpr {
            kind: SpecExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            ty: if is_last { res_ty.cloned() } else { None },
            rep: if is_last {
                res_rep.clone()
            } else {
                ValueRep::Boxed
            },
        };
    }
    cur
}
