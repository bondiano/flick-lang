//! Match rewriting for scalar-replaced local variants.

use std::mem;

use super::analysis::{MatchedArm, MatchedPat, collect_ctor_arms, find_shared_default_arm};
use super::{InitStrategy, SplitPlan, named_lang_type};
use crate::Known;
use crate::ir::{Arm, Expr, ExprKind, Lit, Pat, Stmt};
use crate::opt::types::filter_binder_types;
use crate::opt::walk::rename;
use flick_ir::{IrType, Lang, Span, TypeRef};

pub(super) fn rewrite_stmt_matches(
    stmt: &mut Stmt,
    name: &str,
    plan: &SplitPlan,
    lang: &Known<'_>,
    preserve_types: bool,
    copy_counter: &mut usize,
) {
    match stmt {
        Stmt::Let { value: v, .. }
        | Stmt::Var { value: v, .. }
        | Stmt::Assign(_, v)
        | Stmt::Expr(v)
        | Stmt::Fun { value: v, .. } => {
            rewrite_expr_matches(v, name, plan, lang, preserve_types, copy_counter);
        }
    }
}

pub(super) fn rewrite_expr_matches(
    e: &mut Expr,
    name: &str,
    plan: &SplitPlan,
    lang: &Known<'_>,
    preserve_types: bool,
    copy_counter: &mut usize,
) {
    e.walk_postorder_mut(&mut |node| {
        rewrite_expr_match_here(node, name, plan, lang, preserve_types, copy_counter);
    });
}

fn rewrite_expr_match_here(
    e: &mut Expr,
    name: &str,
    plan: &SplitPlan,
    lang: &Known<'_>,
    preserve_types: bool,
    copy_counter: &mut usize,
) {
    let ExprKind::Match(scrut, _) = &e.kind else {
        return;
    };
    if !matches!(&scrut.kind, ExprKind::Local(l) if l == name) {
        return;
    }
    let span = e.span;
    let match_ty = e.ty.clone();
    let ExprKind::Match(_, arms) = mem::replace(&mut e.kind, ExprKind::Lit(Lit::Unit)) else {
        unreachable!()
    };
    let per_ctor = collect_ctor_arms(&arms, &plan.ty_module, &plan.ty_name, &plan.ctors);
    let mut arm_used = vec![false; arms.len()];

    if plan.ctors.len() == 1 {
        *e = build_ctor_branch(
            0,
            &per_ctor[0],
            &arms,
            &mut arm_used,
            plan,
            lang,
            span,
            match_ty.as_ref(),
            preserve_types,
            copy_counter,
        );
        return;
    }

    let InitStrategy::VarSplit {
        tag_var: Some(tag_var),
    } = &plan.strategy
    else {
        unreachable!("multi-ctor split always has a tag variable");
    };
    let int_ty = preserve_types
        .then(|| named_lang_type(lang, Lang::Int))
        .flatten();
    let shared_default = find_shared_default_arm(&per_ctor, &arms);
    let mut outer_arms = Vec::new();
    let non_default_ctors: Vec<usize> = (0..plan.ctors.len())
        .filter(|ci| !shared_default.as_ref().is_some_and(|(_, g)| g.contains(ci)))
        .collect();

    for (pos, &ci) in non_default_ctors.iter().enumerate() {
        let is_last_overall = shared_default.is_none() && pos + 1 == non_default_ctors.len();
        let pat = if is_last_overall {
            Pat::Wild
        } else {
            Pat::Lit(Lit::Int(
                i32::try_from(ci).expect("constructor index fits i32"),
            ))
        };
        let body = build_ctor_branch(
            ci,
            &per_ctor[ci],
            &arms,
            &mut arm_used,
            plan,
            lang,
            span,
            match_ty.as_ref(),
            preserve_types,
            copy_counter,
        );
        outer_arms.push(Arm {
            pat,
            binder_types: Vec::new(),
            guard: None,
            body,
        });
    }

    if let Some((arm_idx, _)) = shared_default {
        let mut body = arms[arm_idx].body.clone();
        if mem::replace(&mut arm_used[arm_idx], true) {
            *copy_counter += 1;
            rename(&mut body, &format!("${}$v{}", plan.name, *copy_counter));
        }
        outer_arms.push(Arm {
            pat: Pat::Wild,
            binder_types: Vec::new(),
            guard: None,
            body,
        });
    }

    let tag_expr = Expr::with_ty(ExprKind::Var(tag_var.clone()), span, int_ty);
    *e = Expr::with_ty(
        ExprKind::Match(Box::new(tag_expr), outer_arms),
        span,
        match_ty,
    );
}

struct ClonedArm {
    guard: Option<Expr>,
    body: Expr,
    binder_types: Vec<(String, TypeRef)>,
    suffix: Option<String>,
}

fn clone_arm(
    arms: &[Arm],
    arm_idx: usize,
    arm_used: &mut [bool],
    plan_name: &str,
    copy_counter: &mut usize,
) -> ClonedArm {
    let arm = &arms[arm_idx];
    let mut guard = arm.guard.clone();
    let mut body = arm.body.clone();
    let mut binder_types = arm.binder_types.clone();
    let suffix = if mem::replace(&mut arm_used[arm_idx], true) {
        *copy_counter += 1;
        let s = format!("${plan_name}$v{}", *copy_counter);
        if let Some(g) = &mut guard {
            rename(g, &s);
        }
        rename(&mut body, &s);
        for (bname, _) in &mut binder_types {
            bname.push_str(&s);
        }
        Some(s)
    } else {
        None
    };
    ClonedArm {
        guard,
        body,
        binder_types,
        suffix,
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn build_ctor_branch(
    ci: usize,
    matched: &[MatchedArm],
    arms: &[Arm],
    arm_used: &mut [bool],
    plan: &SplitPlan,
    lang: &Known<'_>,
    span: Span,
    match_ty: Option<&TypeRef>,
    preserve_types: bool,
    copy_counter: &mut usize,
) -> Expr {
    let read_indices: Vec<usize> = plan.read_fields[ci]
        .iter()
        .enumerate()
        .filter_map(|(fi, &r)| r.then_some(fi))
        .collect();

    // Fast path: single unguarded irrefutable arm -> direct `let` bindings.
    if matched.len() == 1
        && arms[matched[0].arm_idx].guard.is_none()
        && matched[0].pat.is_irrefutable()
        && !matches!(matched[0].pat, MatchedPat::ConOr(_))
    {
        let ClonedArm {
            body,
            binder_types: bt,
            suffix,
            ..
        } = clone_arm(arms, matched[0].arm_idx, arm_used, &plan.name, copy_counter);
        let mut lets = Vec::new();
        if let MatchedPat::Con(subpats) = &matched[0].pat {
            for &fi in &read_indices {
                let mut sub = subpats[fi].clone();
                if let Some(s) = &suffix {
                    rename_pat_binders(&mut sub, s);
                }
                if matches!(sub, Pat::Wild) {
                    continue;
                }
                let sub_bt = filter_binder_types(&sub, &bt);
                let field_val = plan.field_read_expr(ci, fi, span, preserve_types);
                lets.push(Stmt::let_typed(sub, sub_bt, field_val));
            }
        }
        return if lets.is_empty() {
            body
        } else if lets.len() == 1
            && matches!(&lets[0], Stmt::Let { pat: Pat::Bind(b), .. } if matches!(&body.kind, ExprKind::Local(l) if l == b))
        {
            let Stmt::Let { value, .. } = lets.pop().expect("lets len checked as 1") else {
                unreachable!()
            };
            value
        } else {
            Expr::with_ty(
                ExprKind::Block(lets, Box::new(body)),
                span,
                match_ty.cloned(),
            )
        };
    }

    // Zero read fields (must have guards if `matched.len() > 1` or single guarded arm).
    if read_indices.is_empty() {
        let unit_ty = preserve_types
            .then(|| named_lang_type(lang, Lang::Unit))
            .flatten();
        let sub_arms: Vec<Arm> = matched
            .iter()
            .map(|entry| {
                let cloned = clone_arm(arms, entry.arm_idx, arm_used, &plan.name, copy_counter);
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: cloned.guard,
                    body: cloned.body,
                }
            })
            .collect();
        // If all arms except the last have guards and the last is unguarded, lower to `if` chain.
        if sub_arms.last().is_some_and(|a| a.guard.is_none()) {
            let mut iter = sub_arms.into_iter().rev();
            let mut acc = iter.next().expect("sub_arms non-empty").body;
            for arm in iter {
                if let Some(g) = arm.guard {
                    acc = Expr::with_ty(
                        ExprKind::If(Box::new(g), Box::new(arm.body), Box::new(acc)),
                        span,
                        match_ty.cloned(),
                    );
                } else {
                    acc = arm.body;
                }
            }
            return acc;
        }
        let scrut = Expr::with_ty(ExprKind::Lit(Lit::Unit), span, unit_ty);
        return Expr::with_ty(
            ExprKind::Match(Box::new(scrut), sub_arms),
            span,
            match_ty.cloned(),
        );
    }

    // Exactly one read field: match directly on that field's local/var.
    if read_indices.len() == 1 {
        let fi = read_indices[0];
        let scrut = plan.field_read_expr(ci, fi, span, preserve_types);
        let sub_arms: Vec<Arm> = matched
            .iter()
            .map(|entry| {
                let ClonedArm {
                    guard,
                    body,
                    binder_types: bt,
                    suffix,
                } = clone_arm(arms, entry.arm_idx, arm_used, &plan.name, copy_counter);
                let mut pat = match &entry.pat {
                    MatchedPat::Wild => Pat::Wild,
                    MatchedPat::Con(subs) => subs[fi].clone(),
                    MatchedPat::ConOr(alts) => {
                        Pat::Or(alts.iter().map(|subs| subs[fi].clone()).collect())
                    }
                };
                if let Some(s) = &suffix {
                    rename_pat_binders(&mut pat, s);
                }
                let sub_bt = filter_binder_types(&pat, &bt);
                Arm {
                    pat,
                    binder_types: sub_bt,
                    guard,
                    body,
                }
            })
            .collect();
        return Expr::with_ty(
            ExprKind::Match(Box::new(scrut), sub_arms),
            span,
            match_ty.cloned(),
        );
    }

    // Multiple read fields with refutable patterns or guards: match on a tuple of read fields.
    let field_exprs: Vec<Expr> = read_indices
        .iter()
        .map(|&fi| plan.field_read_expr(ci, fi, span, preserve_types))
        .collect();
    let tuple_ty = preserve_types
        .then(|| {
            field_exprs
                .iter()
                .map(|e| e.ty.clone())
                .collect::<Option<Vec<_>>>()
                .map(|ts| TypeRef::new(IrType::Tuple(ts)))
        })
        .flatten();
    let scrut = Expr::with_ty(ExprKind::Tuple(field_exprs), span, tuple_ty);
    let sub_arms: Vec<Arm> = matched
        .iter()
        .map(|entry| {
            let ClonedArm {
                guard,
                body,
                binder_types: bt,
                suffix,
            } = clone_arm(arms, entry.arm_idx, arm_used, &plan.name, copy_counter);
            let mut pat = match &entry.pat {
                MatchedPat::Wild => Pat::Wild,
                MatchedPat::Con(subs) => {
                    Pat::Tuple(read_indices.iter().map(|&fi| subs[fi].clone()).collect())
                }
                MatchedPat::ConOr(alts) => Pat::Or(
                    alts.iter()
                        .map(|subs| {
                            Pat::Tuple(read_indices.iter().map(|&fi| subs[fi].clone()).collect())
                        })
                        .collect(),
                ),
            };
            if let Some(s) = &suffix {
                rename_pat_binders(&mut pat, s);
            }
            let sub_bt = filter_binder_types(&pat, &bt);
            Arm {
                pat,
                binder_types: sub_bt,
                guard,
                body,
            }
        })
        .collect();
    Expr::with_ty(
        ExprKind::Match(Box::new(scrut), sub_arms),
        span,
        match_ty.cloned(),
    )
}

fn rename_pat_binders(pat: &mut Pat, suffix: &str) {
    match pat {
        Pat::Bind(name) => name.push_str(suffix),
        Pat::Wild | Pat::Lit(_) => {}
        Pat::Tuple(items) | Pat::Con(_, items) | Pat::Or(items) => {
            for p in items {
                rename_pat_binders(p, suffix);
            }
        }
        Pat::List(items, rest) => {
            for p in items {
                rename_pat_binders(p, suffix);
            }
            if let Some(r) = rest {
                rename_pat_binders(r, suffix);
            }
        }
        Pat::Record(fields) => {
            for (_, p) in fields {
                rename_pat_binders(p, suffix);
            }
        }
        Pat::As(inner, name) => {
            rename_pat_binders(inner, suffix);
            name.push_str(suffix);
        }
    }
}
