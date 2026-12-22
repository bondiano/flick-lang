//! Initialization rewriting for scalar-replaced local variants.

use super::analysis::{known_arm_binding, resolve_con_expr};
use super::{FieldStorage, InitStrategy, SplitPlan, named_lang_type};
use crate::Known;
use crate::ir::{Expr, ExprKind, Lit, Pat, Stmt};
use crate::opt::walk::droppable;
use flick_ir::{Constructor, Lang, Stage, TypeRef};

pub(super) fn build_init_stmts(
    mut value: Expr,
    plan: &SplitPlan,
    block_ctors: &[(String, Expr)],
    lang: &Known<'_>,
    preserve_types: bool,
) -> Vec<Stmt> {
    let unit_ty = preserve_types
        .then(|| named_lang_type(lang, Lang::Unit))
        .flatten();
    let int_ty = preserve_types
        .then(|| named_lang_type(lang, Lang::Int))
        .flatten();

    match &plan.strategy {
        InitStrategy::DirectSingle => {
            let mut out = Vec::new();
            unwrap_direct_single(value, plan, preserve_types, &mut out);
            out
        }
        InitStrategy::SingleCtorZeroFields => {
            let mut known = block_ctors.to_vec();
            rewrite_choice_to_unit(
                &mut value,
                &mut known,
                plan,
                None,
                unit_ty.as_ref(),
                int_ty.as_ref(),
            );
            vec![Stmt::Expr(value)]
        }
        InitStrategy::SingleCtorOneField { field_index } => {
            let field_ty = preserve_types
                .then(|| plan.ctors[0].field_tys[*field_index].clone())
                .flatten();
            let mut known = block_ctors.to_vec();
            rewrite_choice_to_single_field(
                &mut value,
                &mut known,
                *field_index,
                field_ty.as_ref(),
                &plan.name,
            );
            let FieldStorage::Local(local_name) = plan.storage[0][*field_index]
                .as_ref()
                .expect("single field has local")
            else {
                unreachable!()
            };
            let bt = field_ty
                .clone()
                .map_or_default(|t| vec![(local_name.clone(), t)]);
            vec![Stmt::let_typed(Pat::Bind(local_name.clone()), bt, value)]
        }
        InitStrategy::VarSplit { tag_var } => {
            let mut out = Vec::new();
            if let Some(tag) = tag_var {
                let init = Expr::with_ty(ExprKind::Lit(Lit::Int(0)), plan.span, int_ty.clone());
                out.push(Stmt::var(tag.clone(), int_ty.clone(), init));
            }
            for (ci, row) in plan.storage.iter().enumerate() {
                for (fi, slot) in row.iter().enumerate() {
                    if let Some(FieldStorage::Var { name, init }) = slot {
                        let var_ty = preserve_types
                            .then(|| {
                                plan.ctors[ci].field_tys[fi]
                                    .clone()
                                    .or_else(|| init.ty.clone())
                            })
                            .flatten();
                        out.push(Stmt::var(name.clone(), var_ty, (**init).clone()));
                    }
                }
            }
            let mut known = block_ctors.to_vec();
            rewrite_choice_to_unit(
                &mut value,
                &mut known,
                plan,
                tag_var.as_deref(),
                unit_ty.as_ref(),
                int_ty.as_ref(),
            );
            out.push(Stmt::Expr(value));
            out
        }
    }
}

fn unwrap_direct_single(e: Expr, plan: &SplitPlan, preserve_types: bool, out: &mut Vec<Stmt>) {
    if matches!(e.kind, ExprKind::Block(..)) {
        let ExprKind::Block(stmts, tail) = e.into_kind() else {
            unreachable!()
        };
        out.extend(stmts);
        unwrap_direct_single(*tail, plan, preserve_types, out);
    } else {
        let (_, args) = take_con_args(e);
        for (fi, arg) in args.into_iter().enumerate() {
            if let Some(FieldStorage::Local(local_name)) = &plan.storage[0][fi] {
                let bt = preserve_types
                    .then(|| {
                        plan.ctors[0].field_tys[fi]
                            .clone()
                            .or_else(|| arg.ty.clone())
                    })
                    .flatten()
                    .map_or_default(|t| vec![(local_name.clone(), t)]);
                out.push(Stmt::let_typed(Pat::Bind(local_name.clone()), bt, arg));
            } else if !droppable(&arg) {
                out.push(Stmt::Expr(arg));
            }
        }
    }
}

fn rewrite_choice_to_single_field(
    e: &mut Expr,
    known: &mut Vec<(String, Expr)>,
    field_index: usize,
    field_ty: Option<&TypeRef>,
    base_name: &str,
) {
    match &mut e.kind {
        ExprKind::Block(_, tail) => {
            e.ty = field_ty.cloned();
            rewrite_choice_to_single_field(tail, known, field_index, field_ty, base_name);
        }
        ExprKind::If(_, then, els) => {
            e.ty = field_ty.cloned();
            rewrite_choice_to_single_field(then, known, field_index, field_ty, base_name);
            rewrite_choice_to_single_field(els, known, field_index, field_ty, base_name);
        }
        ExprKind::Match(scrut, arms) => {
            e.ty = field_ty.cloned();
            for arm in arms {
                let mark = known.len();
                if let Some(binding) = known_arm_binding(scrut, arm) {
                    known.push(binding);
                }
                rewrite_choice_to_single_field(
                    &mut arm.body,
                    known,
                    field_index,
                    field_ty,
                    base_name,
                );
                known.truncate(mark);
            }
        }
        _ => {
            let span = e.span;
            let resolved = resolve_con_expr(e, known).expect("validated branch end");
            let (_, args) = take_con_args(resolved);
            let mut before = Vec::new();
            let mut after = Vec::new();
            let mut chosen: Option<Expr> = None;
            for (fi, arg) in args.into_iter().enumerate() {
                if fi == field_index {
                    chosen = Some(arg);
                } else if !droppable(&arg) {
                    if chosen.is_none() {
                        before.push(Stmt::Expr(arg));
                    } else {
                        after.push(Stmt::Expr(arg));
                    }
                }
            }
            let chosen = chosen.expect("read field index within constructor arity");
            if before.is_empty() && after.is_empty() {
                *e = chosen;
            } else if after.is_empty() {
                *e = Expr::with_ty(
                    ExprKind::Block(before, Box::new(chosen)),
                    span,
                    field_ty.cloned(),
                );
            } else {
                let tmp = format!("{base_name}$tmp");
                let bt = field_ty
                    .cloned()
                    .or_else(|| chosen.ty.clone())
                    .map_or_default(|t| vec![(tmp.clone(), t)]);
                before.push(Stmt::let_typed(Pat::Bind(tmp.clone()), bt, chosen));
                before.extend(after);
                let tail = Expr::with_ty(ExprKind::Local(tmp), span, field_ty.cloned());
                *e = Expr::with_ty(
                    ExprKind::Block(before, Box::new(tail)),
                    span,
                    field_ty.cloned(),
                );
            }
        }
    }
}

fn rewrite_choice_to_unit(
    e: &mut Expr,
    known: &mut Vec<(String, Expr)>,
    plan: &SplitPlan,
    tag_var: Option<&str>,
    unit_ty: Option<&TypeRef>,
    int_ty: Option<&TypeRef>,
) {
    match &mut e.kind {
        ExprKind::Block(_, tail) => {
            e.ty = unit_ty.cloned();
            rewrite_choice_to_unit(tail, known, plan, tag_var, unit_ty, int_ty);
        }
        ExprKind::If(_, then, els) => {
            e.ty = unit_ty.cloned();
            rewrite_choice_to_unit(then, known, plan, tag_var, unit_ty, int_ty);
            rewrite_choice_to_unit(els, known, plan, tag_var, unit_ty, int_ty);
        }
        ExprKind::Match(scrut, arms) => {
            e.ty = unit_ty.cloned();
            for arm in arms {
                let mark = known.len();
                if let Some(binding) = known_arm_binding(scrut, arm) {
                    known.push(binding);
                }
                rewrite_choice_to_unit(&mut arm.body, known, plan, tag_var, unit_ty, int_ty);
                known.truncate(mark);
            }
        }
        _ => {
            let span = e.span;
            let resolved = resolve_con_expr(e, known).expect("validated branch end");
            let (con, args) = take_con_args(resolved);
            let ci = plan
                .ctors
                .iter()
                .position(|c| c.con.name == con.name)
                .expect("validated constructor");
            let mut stmts = Vec::new();
            for (fi, arg) in args.into_iter().enumerate() {
                if let Some(FieldStorage::Var { name, .. }) = &plan.storage[ci][fi] {
                    stmts.push(Stmt::Assign(name.clone(), arg));
                } else if !droppable(&arg) {
                    stmts.push(Stmt::Expr(arg));
                }
            }
            if let Some(tag) = tag_var {
                let tag_id = i32::try_from(ci).expect("constructor index fits i32");
                let tag_lit = Expr::with_ty(ExprKind::Lit(Lit::Int(tag_id)), span, int_ty.cloned());
                stmts.push(Stmt::Assign(tag.to_owned(), tag_lit));
            }
            let unit = Expr::with_ty(ExprKind::Lit(Lit::Unit), span, unit_ty.cloned());
            *e = if stmts.is_empty() {
                unit
            } else {
                Expr::with_ty(
                    ExprKind::Block(stmts, Box::new(unit)),
                    span,
                    unit_ty.cloned(),
                )
            };
        }
    }
}

/// Deconstructs a saturated pure constructor application into `(con, args)` in
/// evaluation order.
fn take_con_args(e: Expr) -> (Constructor, Vec<Expr>) {
    let mut rev_args = Vec::new();
    let mut cur = e;
    while matches!(
        cur.kind,
        ExprKind::App {
            stage: Stage::Pure,
            ..
        }
    ) {
        let ExprKind::App { func, arg, .. } = cur.into_kind() else {
            unreachable!()
        };
        rev_args.push(*arg);
        cur = *func;
    }
    let ExprKind::Con(con) = cur.into_kind() else {
        unreachable!("validated constructor application");
    };
    rev_args.reverse();
    (con, rev_args)
}
