//! Per-element pipeline emission inside a fused `List` loop body.

use std::slice;

use super::rewrite::{ChainTypes, PreparedStep};
use super::zip::StepFn1;
use crate::ir::{
    Arith, Arm, BinOp, Constructor, Expr, ExprKind, IrType, Num, Pat, Span, Stage, Stmt, TypeRef,
};
use crate::opt::fuse::fresh_name;
use crate::opt::walk::droppable;

struct EmitCtx<'a> {
    done_var: Option<&'a str>,
    fresh: &'a mut usize,
    tys: &'a ChainTypes,
}

pub(super) fn emit_pipeline(
    steps: &[PreparedStep],
    elem: Expr,
    done_var: Option<&str>,
    fresh: &mut usize,
    tys: &ChainTypes,
) -> Expr {
    let mut ctx = EmitCtx {
        done_var,
        fresh,
        tys,
    };
    emit_pipeline_ctx(steps, elem, &mut ctx)
}

fn emit_pipeline_ctx(steps: &[PreparedStep], elem: Expr, ctx: &mut EmitCtx<'_>) -> Expr {
    let span = elem.span;
    if steps.is_empty() {
        return Expr::with_ty(ExprKind::Yield(Box::new(elem)), span, ctx.tys.unit.clone());
    }
    let (step, rest) = (&steps[0], &steps[1..]);
    if step.is_fold() && !rest.is_empty() {
        return emit_shared_folds(step, rest, elem, ctx, span);
    }
    match step {
        PreparedStep::Map(func) => emit_map_step(func, rest, elem, ctx, span),
        PreparedStep::Filter(pred) => emit_filter_step(pred, rest, elem, ctx, span),
        PreparedStep::FilterMap {
            func,
            some_con,
            out_elem_ty,
        } => emit_filter_map_step(func, some_con, out_elem_ty.as_ref(), rest, elem, ctx, span),
        PreparedStep::Take { rem_var } => emit_take_step(rem_var, rest, elem, ctx, span),
        PreparedStep::TakeWhile { pred } => emit_take_while_step(pred, rest, elem, ctx, span),
        PreparedStep::FoldLeft {
            func,
            acc_var,
            acc_ty,
        } => {
            let cur_acc = Expr::with_ty(ExprKind::Var(acc_var.clone()), span, acc_ty.clone());
            let next_acc = func.apply(cur_acc, elem);
            ctx.tys.assign_block(acc_var, next_acc, span)
        }
        PreparedStep::Length { count_var } => emit_length_step(count_var, elem, ctx.tys, span),
        PreparedStep::Sum {
            acc_var,
            sum_ty,
            add_method,
        } => emit_sum_step(
            acc_var,
            sum_ty.as_ref(),
            add_method.as_ref(),
            elem,
            ctx.tys,
            span,
        ),
        PreparedStep::Any { pred, acc_var } => {
            emit_short_pred_step(pred, acc_var, true, elem, ctx.done_var, ctx.tys, span)
        }
        PreparedStep::All { pred, acc_var } => {
            emit_short_pred_step(pred, acc_var, false, elem, ctx.done_var, ctx.tys, span)
        }
        PreparedStep::CountBy { pred, count_var } => {
            let test = pred.apply(elem);
            let inc_val = add_int_one(count_var, ctx.tys, span);
            Expr::with_ty(
                ExprKind::If(
                    Box::new(test),
                    Box::new(ctx.tys.assign_block(count_var, inc_val, span)),
                    Box::new(ctx.tys.unit_expr(span)),
                ),
                span,
                ctx.tys.unit.clone(),
            )
        }
        PreparedStep::Find {
            pred,
            acc_var,
            some_con,
            opt_ty,
        } => emit_find_step(pred, acc_var, some_con, opt_ty.as_ref(), elem, ctx, span),
        PreparedStep::First {
            acc_var,
            some_con,
            opt_ty,
        } => emit_first_step(acc_var, some_con, opt_ty.as_ref(), elem, ctx, span),
    }
}

fn emit_map_step(
    func: &StepFn1,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let mapped = func.apply(elem);
    let m_span = mapped.span;
    let m_ty = mapped.ty.clone();
    let v = fresh_name(ctx.fresh);
    let bt = m_ty.clone().map_or_default(|t| vec![(v.clone(), t)]);
    let local = Expr::with_ty(ExprKind::Local(v.clone()), m_span, m_ty);
    let next = emit_pipeline_ctx(rest, local, ctx);
    Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::let_typed(Pat::Bind(v), bt, mapped)],
            Box::new(next),
        ),
        span,
        ctx.tys.unit.clone(),
    )
}

/// `elem` as a local that can be read twice, with the binding it needs.
fn named(elem: Expr, fresh: &mut usize, span: Span) -> (Option<Stmt>, Expr) {
    if matches!(elem.kind, ExprKind::Local(_)) {
        return (None, elem);
    }
    let v = fresh_name(fresh);
    let e_ty = elem.ty.clone();
    let bt = e_ty.clone().map_or_default(|t| vec![(v.clone(), t)]);
    let r = Expr::with_ty(ExprKind::Local(v.clone()), span, e_ty);
    (Some(Stmt::let_typed(Pat::Bind(v), bt, elem)), r)
}

/// Hands one element to `fold`, then to the folds in `rest`.
fn emit_shared_folds(
    fold: &PreparedStep,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let (bind_stmt, elem_ref) = named(elem, ctx.fresh, span);
    let mut stmts = Vec::from_iter(bind_stmt);
    for steps in [slice::from_ref(fold), rest] {
        let fed = emit_pipeline_ctx(steps, elem_ref.clone(), ctx);
        stmts.push(Stmt::Expr(fed));
    }
    Expr::with_ty(
        ExprKind::Block(stmts, Box::new(ctx.tys.unit_expr(span))),
        span,
        ctx.tys.unit.clone(),
    )
}

fn emit_filter_step(
    pred: &StepFn1,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let (bind_stmt, elem_ref) = named(elem, ctx.fresh, span);
    let test = pred.apply(elem_ref.clone());
    let next = emit_pipeline_ctx(rest, elem_ref, ctx);
    let cond = Expr::with_ty(
        ExprKind::If(
            Box::new(test),
            Box::new(next),
            Box::new(ctx.tys.unit_expr(span)),
        ),
        span,
        ctx.tys.unit.clone(),
    );
    match bind_stmt {
        Some(st) => Expr::with_ty(
            ExprKind::Block(vec![st], Box::new(cond)),
            span,
            ctx.tys.unit.clone(),
        ),
        None => cond,
    }
}

fn emit_filter_map_step(
    func: &StepFn1,
    some_con: &Constructor,
    out_elem_ty: Option<&TypeRef>,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let opt_expr = func.apply(elem);
    let y = fresh_name(ctx.fresh);
    let y_ty = out_elem_ty.cloned();
    let bt = y_ty.clone().map_or_default(|t| vec![(y.clone(), t)]);
    let y_local = Expr::with_ty(ExprKind::Local(y.clone()), span, y_ty);
    let next = emit_pipeline_ctx(rest, y_local, ctx);
    Expr::with_ty(
        ExprKind::Match(
            Box::new(opt_expr),
            vec![
                Arm {
                    pat: Pat::Con(some_con.clone(), vec![Pat::Bind(y)]),
                    binder_types: bt,
                    guard: None,
                    body: next,
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: None,
                    body: ctx.tys.unit_expr(span),
                },
            ],
        ),
        span,
        ctx.tys.unit.clone(),
    )
}

fn emit_short_pred_step(
    pred: &StepFn1,
    acc_var: &str,
    stop_on_true: bool,
    elem: Expr,
    done_var: Option<&str>,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let test = pred.apply(elem);
    emit_short_pred_body(test, acc_var, stop_on_true, done_var, tys, span)
}

pub(super) fn emit_short_pred_body(
    test: Expr,
    acc_var: &str,
    stop_on_true: bool,
    done_var: Option<&str>,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let d = done_var.expect("any/all sets done_var");
    let stop_block = Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::Assign(acc_var.to_owned(), tys.bool_expr(stop_on_true, span)),
                Stmt::Assign(d.to_owned(), tys.bool_expr(true, span)),
            ],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let (then_b, else_b) = if stop_on_true {
        (stop_block, tys.unit_expr(span))
    } else {
        (tys.unit_expr(span), stop_block)
    };
    Expr::with_ty(
        ExprKind::If(Box::new(test), Box::new(then_b), Box::new(else_b)),
        span,
        tys.unit.clone(),
    )
}

pub(super) fn add_int_one(var_name: &str, tys: &ChainTypes, span: Span) -> Expr {
    Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(Expr::with_ty(
                ExprKind::Var(var_name.to_owned()),
                span,
                tys.int.clone(),
            )),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        tys.int.clone(),
    )
}

fn emit_take_step(
    rem_var: &str,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let next = emit_pipeline_ctx(rest, elem, ctx);
    emit_take_prefix(rem_var, ctx.done_var, next, ctx.tys, span)
}

fn emit_take_while_step(
    pred: &StepFn1,
    rest: &[PreparedStep],
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let d = ctx.done_var.expect("take_while sets done_var");
    let (bind_stmt, elem_ref) = named(elem, ctx.fresh, span);
    let test = pred.apply(elem_ref.clone());
    let next = emit_pipeline_ctx(rest, elem_ref, ctx);
    let stop = ctx.tys.assign_block(d, ctx.tys.bool_expr(true, span), span);
    let cond = Expr::with_ty(
        ExprKind::If(Box::new(test), Box::new(next), Box::new(stop)),
        span,
        ctx.tys.unit.clone(),
    );
    match bind_stmt {
        Some(st) => Expr::with_ty(
            ExprKind::Block(vec![st], Box::new(cond)),
            span,
            ctx.tys.unit.clone(),
        ),
        None => cond,
    }
}

fn emit_find_step(
    pred: &StepFn1,
    acc_var: &str,
    some_con: &Constructor,
    opt_ty: Option<&TypeRef>,
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let d = ctx.done_var.expect("find sets done_var");
    let (bind_stmt, elem_ref) = named(elem, ctx.fresh, span);
    let test = pred.apply(elem_ref.clone());
    let some_val = wrap_some(some_con, elem_ref, opt_ty, span);
    let hit = Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::Assign(acc_var.to_owned(), some_val),
                Stmt::Assign(d.to_owned(), ctx.tys.bool_expr(true, span)),
            ],
            Box::new(ctx.tys.unit_expr(span)),
        ),
        span,
        ctx.tys.unit.clone(),
    );
    let cond = Expr::with_ty(
        ExprKind::If(
            Box::new(test),
            Box::new(hit),
            Box::new(ctx.tys.unit_expr(span)),
        ),
        span,
        ctx.tys.unit.clone(),
    );
    match bind_stmt {
        Some(st) => Expr::with_ty(
            ExprKind::Block(vec![st], Box::new(cond)),
            span,
            ctx.tys.unit.clone(),
        ),
        None => cond,
    }
}

fn emit_first_step(
    acc_var: &str,
    some_con: &Constructor,
    opt_ty: Option<&TypeRef>,
    elem: Expr,
    ctx: &mut EmitCtx<'_>,
    span: Span,
) -> Expr {
    let d = ctx.done_var.expect("first sets done_var");
    let some_val = wrap_some(some_con, elem, opt_ty, span);
    Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::Assign(acc_var.to_owned(), some_val),
                Stmt::Assign(d.to_owned(), ctx.tys.bool_expr(true, span)),
            ],
            Box::new(ctx.tys.unit_expr(span)),
        ),
        span,
        ctx.tys.unit.clone(),
    )
}

fn wrap_some(some_con: &Constructor, elem: Expr, opt_ty: Option<&TypeRef>, span: Span) -> Expr {
    let fn_ty = elem.ty.as_ref().zip(opt_ty).map(|(et, ot)| {
        TypeRef::new(IrType::Fun {
            param: et.clone(),
            stage: Stage::Pure,
            result: ot.clone(),
        })
    });
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(ExprKind::Con(some_con.clone()), span, fn_ty)),
            arg: Box::new(elem),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        opt_ty.cloned(),
    )
}

pub(super) fn emit_take_prefix(
    rem_var: &str,
    done_var: Option<&str>,
    next: Expr,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let dec_val = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Sub, Num::Int),
            Box::new(Expr::with_ty(
                ExprKind::Var(rem_var.to_owned()),
                span,
                tys.int.clone(),
            )),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        tys.int.clone(),
    );
    let d = done_var.expect("take sets done_var");
    let check_done = Expr::with_ty(
        ExprKind::If(
            Box::new(Expr::with_ty(
                ExprKind::Binary(
                    BinOp::Le,
                    Box::new(Expr::with_ty(
                        ExprKind::Var(rem_var.to_owned()),
                        span,
                        tys.int.clone(),
                    )),
                    Box::new(tys.int_expr(0, span)),
                ),
                span,
                tys.bool_ty.clone(),
            )),
            Box::new(tys.assign_block(d, tys.bool_expr(true, span), span)),
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::Assign(rem_var.to_owned(), dec_val),
                Stmt::Expr(check_done),
            ],
            Box::new(next),
        ),
        span,
        tys.unit.clone(),
    )
}

fn emit_length_step(count_var: &str, elem: Expr, tys: &ChainTypes, span: Span) -> Expr {
    let inc_val = add_int_one(count_var, tys, span);
    if droppable(&elem) {
        tys.assign_block(count_var, inc_val, span)
    } else {
        Expr::with_ty(
            ExprKind::Block(
                vec![
                    Stmt::Expr(elem),
                    Stmt::Assign(count_var.to_owned(), inc_val),
                ],
                Box::new(tys.unit_expr(span)),
            ),
            span,
            tys.unit.clone(),
        )
    }
}

fn emit_sum_step(
    acc_var: &str,
    sum_ty: Option<&TypeRef>,
    add_method: Option<&Expr>,
    elem: Expr,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let cur_acc = Expr::with_ty(ExprKind::Var(acc_var.to_owned()), span, sum_ty.cloned());
    let next_acc = if let Some(add_fn) = add_method {
        let mid_ty = sum_ty.map(|t| {
            TypeRef::new(IrType::Fun {
                param: t.clone(),
                stage: Stage::Pure,
                result: t.clone(),
            })
        });
        let app1 = Expr::with_ty(
            ExprKind::App {
                func: Box::new(add_fn.clone()),
                arg: Box::new(cur_acc),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            mid_ty,
        );
        Expr::with_ty(
            ExprKind::App {
                func: Box::new(app1),
                arg: Box::new(elem),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            sum_ty.cloned(),
        )
    } else {
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(cur_acc),
                Box::new(elem),
            ),
            span,
            sum_ty.cloned(),
        )
    };
    tys.assign_block(acc_var, next_acc, span)
}
