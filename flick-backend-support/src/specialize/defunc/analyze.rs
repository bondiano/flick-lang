//! Producer decision-tree extraction and capture classification for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Span, TypeRef};

use super::summary::{ProgramSummaries, expr_has_effect_or_suspend};
use super::walk::{
    LocalEnv, collect_free_locals, collect_pat_binders, expr_mentions_local,
    expr_mentions_outer_var, rename_locals_in_expr, rep_type, split_fun_ty, stmt_val, unwrap_app,
};
use super::{DefuncConfig, DefuncSkipReason, strip_lift};
use crate::specialize::{SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, SymbolId, ValueRep};

#[derive(Debug, Clone)]
pub(super) enum FamilyTree {
    BranchIf {
        cond: SpecExpr,
        then_br: Box<FamilyTree>,
        else_br: Box<FamilyTree>,
        span: Span,
    },
    BranchMatch {
        scrut: SpecExpr,
        arms: Vec<FamilyMatchArm>,
        span: Span,
    },
    SetupBlock {
        stmts: Vec<SpecStmt>,
        inner: Box<FamilyTree>,
        span: Span,
    },
    Leaf(usize),
}

#[derive(Debug, Clone)]
pub(super) struct FamilyMatchArm {
    pub(super) pat: SpecPat,
    pub(super) binder_reps: Vec<(String, ValueRep)>,
    pub(super) guard: Option<SpecExpr>,
    pub(super) body: FamilyTree,
}

#[derive(Debug, Clone)]
pub(super) struct CaptureVar {
    pub(super) name: String,
    pub(super) ty: TypeRef,
    pub(super) rep: ValueRep,
    pub(super) branch_local: bool,
}

#[derive(Debug, Clone)]
pub(super) enum MemberKind {
    Lambda {
        params: Vec<SpecParam>,
        body: Box<SpecExpr>,
        whole_ty: Option<TypeRef>,
        ret_ty: Option<TypeRef>,
        span: Span,
    },
    DirectRef {
        target: SymbolId,
        partial_args: Vec<(String, SpecExpr, TypeRef, ValueRep)>,
        ret_ty: Option<TypeRef>,
    },
}

#[derive(Debug, Clone)]
pub(super) struct FamilyMember {
    pub(super) kind: MemberKind,
    pub(super) arity: usize,
    pub(super) captures: Vec<CaptureVar>,
}

#[derive(Debug, Clone)]
pub(super) struct AnalyzedFamily {
    pub(super) tree: FamilyTree,
    pub(super) members: Vec<FamilyMember>,
    pub(super) arity: usize,
    pub(super) factory_prefix: Vec<SpecStmt>,
}

pub(super) fn analyze_family_binding(
    name: &str,
    stmt: &SpecStmt,
    value: &SpecExpr,
    env: &LocalEnv,
    summaries: &ProgramSummaries,
    config: &DefuncConfig,
) -> Result<AnalyzedFamily, (usize, DefuncSkipReason)> {
    if let SpecStmt::Fun {
        rec,
        dicts,
        boxed_fallback,
        ..
    } = stmt
    {
        if *rec {
            return Err((1, DefuncSkipReason::RecursiveCycle));
        }
        if !dicts.is_empty() || *boxed_fallback {
            return Err((0, DefuncSkipReason::EffectfulOrSuspending));
        }
    }

    let mut factory_prefix = Vec::new();
    let mut expanded_env = env.clone();
    let effective_value_owned;
    let effective_value =
        match try_expand_factory_call(value, summaries, &mut expanded_env, &mut factory_prefix) {
            Ok(Some(expanded)) => {
                effective_value_owned = expanded;
                &effective_value_owned
            }
            Ok(None) => value,
            Err(reason) => return Err((0, reason)),
        };

    let mut members = Vec::new();
    let mut branch_locals = BTreeMap::new();
    let tree = extract_tree(
        name,
        effective_value,
        &expanded_env,
        &mut branch_locals,
        summaries,
        &mut members,
        config.max_family_size,
    )?;

    if members.is_empty() {
        return Err((0, DefuncSkipReason::OpaqueCallee));
    }
    if members.len() == 1 || all_same_captureless_direct(&members) {
        return Err((1, DefuncSkipReason::SingleCalleeDirect));
    }
    if members.len() > config.max_family_size {
        return Err((members.len(), DefuncSkipReason::FamilyTooLarge));
    }

    let arity = members[0].arity;
    if arity == 0 || members.iter().any(|m| m.arity != arity) {
        return Err((members.len(), DefuncSkipReason::PartialAppMismatch));
    }

    Ok(AnalyzedFamily {
        tree,
        members,
        arity,
        factory_prefix,
    })
}

fn all_same_captureless_direct(members: &[FamilyMember]) -> bool {
    let Some(MemberKind::DirectRef {
        target: first,
        partial_args,
        ..
    }) = members.first().map(|m| &m.kind)
    else {
        return false;
    };
    if !partial_args.is_empty() {
        return false;
    }
    members.iter().all(|m| {
        matches!(
            &m.kind,
            MemberKind::DirectRef { target, partial_args, .. }
                if target == first && partial_args.is_empty()
        )
    })
}

fn try_expand_factory_call(
    value: &SpecExpr,
    summaries: &ProgramSummaries,
    env: &mut LocalEnv,
    prefix: &mut Vec<SpecStmt>,
) -> Result<Option<SpecExpr>, DefuncSkipReason> {
    let (head, args) = unwrap_app(strip_lift(value));
    let SpecExprKind::CallDirect { target, dicts } = &head.kind else {
        return Ok(None);
    };
    if !dicts.is_empty() {
        return Err(DefuncSkipReason::EffectfulOrSuspending);
    }
    if summaries.factory_cycles.contains(target)
        && !args.is_empty()
        && summaries
            .defs
            .get(target)
            .is_some_and(|s| s.arity == args.len())
    {
        return Err(DefuncSkipReason::RecursiveCycle);
    }
    let Some(summary) = summaries.defs.get(target) else {
        return Ok(None);
    };
    if !summary.is_factory || args.len() != summary.arity {
        return Ok(None);
    }
    let Some(factory) = &summary.factory_def else {
        return Ok(None);
    };
    let SpecExprKind::Lambda { params, body } = &factory.body.kind else {
        return Ok(None);
    };
    if params.len() != args.len() {
        return Ok(None);
    }
    let mut rename = BTreeMap::new();
    for (idx, (param, arg)) in params.iter().zip(args).enumerate() {
        let SpecPat::Bind(orig) = &param.pat else {
            return Ok(None);
        };
        if expr_has_effect_or_suspend(arg, summaries) {
            return Err(DefuncSkipReason::EffectfulOrSuspending);
        }
        let fresh = format!("__df_fa_{idx}_{orig}");
        let arg_ty = arg.ty.clone().or_else(|| rep_type(&param.rep));
        prefix.push(SpecStmt::Let {
            pat: SpecPat::Bind(fresh.clone()),
            binder_reps: vec![(fresh.clone(), param.rep.clone())],
            value: (*arg).clone(),
        });
        env.insert(fresh.clone(), arg_ty, param.rep.clone());
        rename.insert(orig.clone(), fresh);
    }
    let mut cloned_body = (**body).clone();
    rename_locals_in_expr(&mut cloned_body, &rename);
    Ok(Some(cloned_body))
}

#[expect(
    clippy::too_many_lines,
    reason = "recursive decision-tree extraction across If, Match, Block, Lambda, and CallDirect"
)]
fn extract_tree(
    binding_name: &str,
    expr: &SpecExpr,
    outer_env: &LocalEnv,
    branch_locals: &mut BTreeMap<String, (Option<TypeRef>, ValueRep)>,
    summaries: &ProgramSummaries,
    members: &mut Vec<FamilyMember>,
    max_family: usize,
) -> Result<FamilyTree, (usize, DefuncSkipReason)> {
    let e = strip_lift(expr);
    match &e.kind {
        SpecExprKind::If(cond, then_br, else_br) => {
            if expr_has_effect_or_suspend(cond, summaries) {
                return Err((members.len(), DefuncSkipReason::EffectfulOrSuspending));
            }
            if expr_mentions_local(cond, binding_name) {
                return Err((members.len(), DefuncSkipReason::RecursiveCycle));
            }
            let mut then_locals = branch_locals.clone();
            let t = extract_tree(
                binding_name,
                then_br,
                outer_env,
                &mut then_locals,
                summaries,
                members,
                max_family,
            )?;
            let mut else_locals = branch_locals.clone();
            let el = extract_tree(
                binding_name,
                else_br,
                outer_env,
                &mut else_locals,
                summaries,
                members,
                max_family,
            )?;
            Ok(FamilyTree::BranchIf {
                cond: (**cond).clone(),
                then_br: Box::new(t),
                else_br: Box::new(el),
                span: e.span,
            })
        }
        SpecExprKind::Match(scrut, arms) if !arms.is_empty() => {
            if expr_has_effect_or_suspend(scrut, summaries) {
                return Err((members.len(), DefuncSkipReason::EffectfulOrSuspending));
            }
            if expr_mentions_local(scrut, binding_name) {
                return Err((members.len(), DefuncSkipReason::RecursiveCycle));
            }
            let mut out_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                if let Some(g) = &arm.guard
                    && expr_has_effect_or_suspend(g, summaries)
                {
                    return Err((members.len(), DefuncSkipReason::EffectfulOrSuspending));
                }
                let mut arm_locals = branch_locals.clone();
                for (b, rep) in &arm.binder_reps {
                    arm_locals.insert(b.clone(), (rep_type(rep), rep.clone()));
                }
                let sub = extract_tree(
                    binding_name,
                    &arm.body,
                    outer_env,
                    &mut arm_locals,
                    summaries,
                    members,
                    max_family,
                )?;
                out_arms.push(FamilyMatchArm {
                    pat: arm.pat.clone(),
                    binder_reps: arm.binder_reps.clone(),
                    guard: arm.guard.clone(),
                    body: sub,
                });
            }
            Ok(FamilyTree::BranchMatch {
                scrut: (**scrut).clone(),
                arms: out_arms,
                span: e.span,
            })
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut sub_locals = branch_locals.clone();
            for s in stmts {
                if expr_has_effect_or_suspend(stmt_val(s), summaries) {
                    return Err((members.len(), DefuncSkipReason::EffectfulOrSuspending));
                }
                if expr_mentions_local(stmt_val(s), binding_name) {
                    return Err((members.len(), DefuncSkipReason::RecursiveCycle));
                }
                match s {
                    SpecStmt::Let {
                        binder_reps, value, ..
                    } => {
                        for (b, rep) in binder_reps {
                            let ty = if binder_reps.len() == 1 {
                                value.ty.clone().or_else(|| rep_type(rep))
                            } else {
                                rep_type(rep)
                            };
                            sub_locals.insert(b.clone(), (ty, rep.clone()));
                        }
                    }
                    SpecStmt::Expr(_) => {}
                    SpecStmt::Var { .. } | SpecStmt::Assign(..) | SpecStmt::Fun { .. } => {
                        return Err((members.len(), DefuncSkipReason::OpaqueCallee));
                    }
                }
            }
            let inner = extract_tree(
                binding_name,
                tail,
                outer_env,
                &mut sub_locals,
                summaries,
                members,
                max_family,
            )?;
            Ok(FamilyTree::SetupBlock {
                stmts: stmts.clone(),
                inner: Box::new(inner),
                span: e.span,
            })
        }
        SpecExprKind::Lambda { params, body } => {
            if members.len() >= max_family {
                return Err((members.len() + 1, DefuncSkipReason::FamilyTooLarge));
            }
            if expr_has_effect_or_suspend(body, summaries) {
                return Err((members.len() + 1, DefuncSkipReason::EffectfulOrSuspending));
            }
            if expr_mentions_local(body, binding_name) {
                return Err((members.len() + 1, DefuncSkipReason::RecursiveCycle));
            }
            if expr_mentions_outer_var(body, &BTreeSet::new()) {
                return Err((members.len() + 1, DefuncSkipReason::OpaqueCallee));
            }
            let captures = collect_lambda_captures(params, body, outer_env, branch_locals)?;
            let idx = members.len();
            let (_, ret_ty_from_fun) =
                e.ty.as_ref()
                    .map_or((Vec::new(), None), |t| split_fun_ty(t, params.len()));
            members.push(FamilyMember {
                arity: params.len(),
                captures,
                kind: MemberKind::Lambda {
                    params: params.clone(),
                    body: body.clone(),
                    whole_ty: e.ty.clone(),
                    ret_ty: body.ty.clone().or(ret_ty_from_fun),
                    span: e.span,
                },
            });
            Ok(FamilyTree::Leaf(idx))
        }
        SpecExprKind::CallDirect { target, dicts } => {
            if !dicts.is_empty() {
                return Err((members.len() + 1, DefuncSkipReason::EffectfulOrSuspending));
            }
            extract_direct_ref_member(target, &[], summaries, members, max_family)
        }
        SpecExprKind::App { .. } => {
            let (head, args) = unwrap_app(e);
            if let SpecExprKind::CallDirect { target, dicts } = &head.kind {
                if !dicts.is_empty() {
                    return Err((members.len() + 1, DefuncSkipReason::EffectfulOrSuspending));
                }
                extract_direct_ref_member(target, &args, summaries, members, max_family)
            } else {
                Err((members.len(), DefuncSkipReason::OpaqueCallee))
            }
        }
        _ => Err((members.len(), DefuncSkipReason::OpaqueCallee)),
    }
}

fn extract_direct_ref_member(
    target: &SymbolId,
    args: &[&SpecExpr],
    summaries: &ProgramSummaries,
    members: &mut Vec<FamilyMember>,
    max_family: usize,
) -> Result<FamilyTree, (usize, DefuncSkipReason)> {
    if members.len() >= max_family {
        return Err((members.len() + 1, DefuncSkipReason::FamilyTooLarge));
    }
    let Some(summary) = summaries.defs.get(target) else {
        return Err((members.len(), DefuncSkipReason::OpaqueCallee));
    };
    if summary.may_suspend_or_effect {
        return Err((members.len() + 1, DefuncSkipReason::EffectfulOrSuspending));
    }
    if summary.arity <= args.len() {
        return Err((members.len() + 1, DefuncSkipReason::OpaqueCallee));
    }
    let rem_arity = summary.arity - args.len();
    let mut partial_args = Vec::with_capacity(args.len());
    let mut captures = Vec::with_capacity(args.len());
    let idx = members.len();
    for (pidx, arg) in args.iter().enumerate() {
        if expr_has_effect_or_suspend(arg, summaries) {
            return Err((members.len() + 1, DefuncSkipReason::EffectfulOrSuspending));
        }
        let ty = arg
            .ty
            .clone()
            .or_else(|| summary.param_tys.get(pidx).cloned().flatten())
            .ok_or((members.len() + 1, DefuncSkipReason::OpaqueCallee))?;
        let rep = match &arg.rep {
            ValueRep::Unboxed(_) => arg.rep.clone(),
            ValueRep::Boxed => ValueRep::Unboxed(ty.clone()),
        };
        let cap_name = format!("__df_parg_{idx}_{pidx}");
        partial_args.push((cap_name.clone(), (*arg).clone(), ty.clone(), rep.clone()));
        captures.push(CaptureVar {
            name: cap_name,
            ty,
            rep,
            branch_local: true,
        });
    }
    members.push(FamilyMember {
        arity: rem_arity,
        captures,
        kind: MemberKind::DirectRef {
            target: target.clone(),
            partial_args,
            ret_ty: summary.ret_ty.clone(),
        },
    });
    Ok(FamilyTree::Leaf(idx))
}

fn collect_lambda_captures(
    params: &[SpecParam],
    body: &SpecExpr,
    outer_env: &LocalEnv,
    branch_locals: &BTreeMap<String, (Option<TypeRef>, ValueRep)>,
) -> Result<Vec<CaptureVar>, (usize, DefuncSkipReason)> {
    let mut bound = BTreeSet::new();
    for p in params {
        collect_pat_binders(&p.pat, &mut bound);
    }
    let mut free = BTreeSet::new();
    collect_free_locals(body, &bound, &mut free);

    let mut caps = Vec::with_capacity(free.len());
    for name in free {
        let (ty_opt, rep, branch_local) = if let Some((t, r)) = branch_locals.get(&name) {
            (t.clone(), r.clone(), true)
        } else if let Some((t, r)) = outer_env.get(&name) {
            (t.clone(), r.clone(), false)
        } else {
            return Err((0, DefuncSkipReason::OpaqueCallee));
        };
        let ty = ty_opt
            .or_else(|| rep_type(&rep))
            .ok_or((0, DefuncSkipReason::OpaqueCallee))?;
        caps.push(CaptureVar {
            name,
            ty,
            rep,
            branch_local,
        });
    }
    Ok(caps)
}
