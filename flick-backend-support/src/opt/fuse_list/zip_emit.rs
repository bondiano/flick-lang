//! Two-input loop and pair-pipeline emission for `List.zip` and
//! `List.zip_with` pipelines (`#2120`).

use super::recognize::{Function2, some_ctor};
use super::rewrite::{ChainTypes, PreparedStep, hoist_non_atom};
use super::rewrite_driver::{DriverCtx, wrap_generate_or_scalar};
use super::rewrite_emit::{add_int_one, emit_pipeline, emit_short_pred_body, emit_take_prefix};
use super::zip::{StepFn1, StepFn2, ZipMatch, ZipWithMatch};
use crate::Known;
use crate::ir::{
    Arith, Arm, BinOp, Constructor, Expr, ExprKind, IrType, Lang, Num, Pat, Span, Stage, Stmt,
    TypeRef,
};
use crate::opt::fuse::fresh_name;

fn length_call(src: Expr, lang: &Known<'_>, tys: &ChainTypes, span: Span) -> Expr {
    let (lm, ln) = lang.get(Lang::ListLength).expect("checked list_length");
    let fn_ty = src.ty.as_ref().zip(tys.int.as_ref()).map(|(st, it)| {
        TypeRef::new(IrType::Fun {
            param: st.clone(),
            stage: Stage::Pure,
            result: it.clone(),
        })
    });
    let global = Expr::with_ty(
        ExprKind::Global {
            module: lm.to_owned(),
            name: ln.to_owned(),
            type_args: Vec::new(),
        },
        span,
        fn_ty,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(global),
            arg: Box::new(src),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        tys.int.clone(),
    )
}

fn get_call(
    idx: Expr,
    src: Expr,
    elem_ty: Option<&TypeRef>,
    lang: &Known<'_>,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let (gm, gn) = lang.get(Lang::ListGet).expect("checked list_get");
    let opt_ty = lang.get(Lang::Option).zip(elem_ty).map(|((om, on), et)| {
        TypeRef::new(IrType::Named {
            module: om.to_owned(),
            name: on.to_owned(),
            args: vec![et.clone()],
        })
    });
    let mid_ty = src.ty.as_ref().zip(opt_ty.as_ref()).map(|(st, ot)| {
        TypeRef::new(IrType::Fun {
            param: st.clone(),
            stage: Stage::Pure,
            result: ot.clone(),
        })
    });
    let fn_ty = tys.int.as_ref().zip(mid_ty.as_ref()).map(|(it, mt)| {
        TypeRef::new(IrType::Fun {
            param: it.clone(),
            stage: Stage::Pure,
            result: mt.clone(),
        })
    });
    let global = Expr::with_ty(
        ExprKind::Global {
            module: gm.to_owned(),
            name: gn.to_owned(),
            type_args: Vec::new(),
        },
        span,
        fn_ty,
    );
    let app1 = Expr::with_ty(
        ExprKind::App {
            func: Box::new(global),
            arg: Box::new(idx),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        mid_ty,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(app1),
            arg: Box::new(src),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        opt_ty,
    )
}

fn emit_min_len(
    xs_val: &Expr,
    ys_val: &Expr,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();

    let first_len = fresh_name(fresh);
    let first_bt = i_ty
        .clone()
        .map_or_default(|t| vec![(first_len.clone(), t)]);
    pre_stmts.push(Stmt::let_typed(
        Pat::Bind(first_len.clone()),
        first_bt,
        length_call(xs_val.clone(), ctx.lang, tys, span),
    ));

    let second_len = fresh_name(fresh);
    let second_bt = i_ty
        .clone()
        .map_or_default(|t| vec![(second_len.clone(), t)]);
    pre_stmts.push(Stmt::let_typed(
        Pat::Bind(second_len.clone()),
        second_bt,
        length_call(ys_val.clone(), ctx.lang, tys, span),
    ));

    let first_ref = Expr::with_ty(ExprKind::Local(first_len), span, i_ty.clone());
    let second_ref = Expr::with_ty(ExprKind::Local(second_len), span, i_ty.clone());
    let min_expr = Expr::with_ty(
        ExprKind::If(
            Box::new(Expr::with_ty(
                ExprKind::Binary(
                    BinOp::Lt,
                    Box::new(first_ref.clone()),
                    Box::new(second_ref.clone()),
                ),
                span,
                tys.bool_ty.clone(),
            )),
            Box::new(first_ref),
            Box::new(second_ref),
        ),
        span,
        i_ty.clone(),
    );
    let limit = fresh_name(fresh);
    let limit_bt = i_ty.clone().map_or_default(|t| vec![(limit.clone(), t)]);
    pre_stmts.push(Stmt::let_typed(
        Pat::Bind(limit.clone()),
        limit_bt,
        min_expr,
    ));
    Expr::with_ty(ExprKind::Local(limit), span, i_ty)
}

fn match_get_elem(
    idx: Expr,
    list: Expr,
    elem_ty: Option<&TypeRef>,
    bind_name: String,
    body: Expr,
    ctx: &DriverCtx<'_>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let some_con = some_ctor(ctx.lang, elem_ty).expect("checked some");
    let bt = elem_ty
        .cloned()
        .map_or_default(|t| vec![(bind_name.clone(), t)]);
    let get = get_call(idx, list, elem_ty, ctx.lang, tys, span);
    Expr::with_ty(
        ExprKind::Match(
            Box::new(get),
            vec![
                Arm {
                    pat: Pat::Con(some_con, vec![Pat::Bind(bind_name)]),
                    binder_types: bt,
                    guard: None,
                    body,
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: None,
                    body: tys.unit_expr(span),
                },
            ],
        ),
        span,
        tys.unit.clone(),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "explicit two-input loop builder inputs"
)]
fn emit_two_list_loop(
    xs_val: Expr,
    ys_val: Expr,
    left_elem_ty: Option<&TypeRef>,
    right_elem_ty: Option<&TypeRef>,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
    body_fn: impl FnOnce(Expr, Expr, &mut usize) -> Expr,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let n_ref = emit_min_len(&xs_val, &ys_val, ctx, fresh, pre_stmts);

    let i_var = fresh_name(fresh);
    let x_name = fresh_name(fresh);
    let y_name = fresh_name(fresh);
    let x_ref = Expr::with_ty(ExprKind::Local(x_name.clone()), span, left_elem_ty.cloned());
    let y_ref = Expr::with_ty(
        ExprKind::Local(y_name.clone()),
        span,
        right_elem_ty.cloned(),
    );

    let inner_body = body_fn(x_ref, y_ref, fresh);
    let idx_expr = || Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());
    let match_y = match_get_elem(idx_expr(), ys_val, right_elem_ty, y_name, inner_body, ctx);
    let match_x = match_get_elem(idx_expr(), xs_val, left_elem_ty, x_name, match_y, ctx);

    let next_i = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(idx_expr()),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        i_ty.clone(),
    );
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Expr(match_x), Stmt::Assign(i_var.clone(), next_i)],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let lt_cond = Expr::with_ty(
        ExprKind::Binary(BinOp::Lt, Box::new(idx_expr()), Box::new(n_ref)),
        span,
        tys.bool_ty.clone(),
    );
    let loop_cond = ctx.done_var.map_or(lt_cond.clone(), |d| {
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::And,
                Box::new(lt_cond),
                Box::new(Expr::with_ty(
                    ExprKind::Not(Box::new(Expr::with_ty(
                        ExprKind::Var(d.to_owned()),
                        span,
                        tys.bool_ty.clone(),
                    ))),
                    span,
                    tys.bool_ty.clone(),
                )),
            ),
            span,
            tys.bool_ty.clone(),
        )
    });
    let loop_expr = Expr::with_ty(
        ExprKind::Loop {
            condition: Box::new(loop_cond),
            body: Box::new(loop_body),
        },
        span,
        tys.unit.clone(),
    );
    let block = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Var {
                name: i_var,
                ty: i_ty,
                value: tys.int_expr(0, span),
            }],
            Box::new(loop_expr),
        ),
        span,
        tys.unit.clone(),
    );
    wrap_generate_or_scalar(block, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

fn emit_pair_tuple_fallback(
    steps: &[PreparedStep],
    x: Expr,
    y: Expr,
    done_var: Option<&str>,
    fresh: &mut usize,
    tys: &ChainTypes,
) -> Expr {
    let span = x.span;
    let pair_ty =
        x.ty.clone()
            .zip(y.ty.clone())
            .map(|(a, b)| TypeRef::new(IrType::Tuple(vec![a, b])));
    let tup = Expr::with_ty(ExprKind::Tuple(vec![x, y]), span, pair_ty);
    emit_pipeline(steps, tup, done_var, fresh, tys)
}

fn emit_pair_filter_map(
    opt_expr: Expr,
    some_con: &Constructor,
    out_elem_ty: Option<&TypeRef>,
    rest: &[PreparedStep],
    done_var: Option<&str>,
    fresh: &mut usize,
    tys: &ChainTypes,
) -> Expr {
    let span = opt_expr.span;
    let v = fresh_name(fresh);
    let v_ty = out_elem_ty.cloned();
    let bt = v_ty.clone().map_or_default(|t| vec![(v.clone(), t)]);
    let local = Expr::with_ty(ExprKind::Local(v.clone()), span, v_ty);
    let next = emit_pipeline(rest, local, done_var, fresh, tys);
    Expr::with_ty(
        ExprKind::Match(
            Box::new(opt_expr),
            vec![
                Arm {
                    pat: Pat::Con(some_con.clone(), vec![Pat::Bind(v)]),
                    binder_types: bt,
                    guard: None,
                    body: next,
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: None,
                    body: tys.unit_expr(span),
                },
            ],
        ),
        span,
        tys.unit.clone(),
    )
}

fn emit_pair_pipeline(
    steps: &[PreparedStep],
    x: Expr,
    y: Expr,
    done_var: Option<&str>,
    fresh: &mut usize,
    tys: &ChainTypes,
) -> Expr {
    let span = x.span;
    let Some((step, rest)) = steps.split_first() else {
        return emit_pair_tuple_fallback(steps, x, y, done_var, fresh, tys);
    };
    if step.is_fold() && !rest.is_empty() {
        return emit_pair_tuple_fallback(steps, x, y, done_var, fresh, tys);
    }
    match step {
        PreparedStep::Take { rem_var } => {
            let next = emit_pair_pipeline(rest, x, y, done_var, fresh, tys);
            emit_take_prefix(rem_var, done_var, next, tys, span)
        }
        PreparedStep::Filter(StepFn1::Pair(pf)) => {
            let test = pf.apply_pair(x.clone(), y.clone());
            let next = emit_pair_pipeline(rest, x, y, done_var, fresh, tys);
            Expr::with_ty(
                ExprKind::If(
                    Box::new(test),
                    Box::new(next),
                    Box::new(tys.unit_expr(span)),
                ),
                span,
                tys.unit.clone(),
            )
        }
        PreparedStep::Map(StepFn1::Pair(pf)) => {
            let mapped = pf.apply_pair(x, y);
            let m_span = mapped.span;
            let m_ty = mapped.ty.clone();
            let v = fresh_name(fresh);
            let bt = m_ty.clone().map_or_default(|t| vec![(v.clone(), t)]);
            let local = Expr::with_ty(ExprKind::Local(v.clone()), m_span, m_ty);
            let next = emit_pipeline(rest, local, done_var, fresh, tys);
            Expr::with_ty(
                ExprKind::Block(
                    vec![Stmt::let_typed(Pat::Bind(v), bt, mapped)],
                    Box::new(next),
                ),
                span,
                tys.unit.clone(),
            )
        }
        PreparedStep::FilterMap {
            func: StepFn1::Pair(pf),
            some_con,
            out_elem_ty,
        } => emit_pair_filter_map(
            pf.apply_pair(x, y),
            some_con,
            out_elem_ty.as_ref(),
            rest,
            done_var,
            fresh,
            tys,
        ),
        PreparedStep::FoldLeft {
            func: StepFn2::Pair(pf),
            acc_var,
            acc_ty,
        } => {
            let cur_acc = Expr::with_ty(ExprKind::Var(acc_var.clone()), span, acc_ty.clone());
            tys.assign_block(acc_var, pf.apply_pair(cur_acc, x, y), span)
        }
        PreparedStep::All {
            pred: StepFn1::Pair(pf),
            acc_var,
        } => emit_short_pred_body(pf.apply_pair(x, y), acc_var, false, done_var, tys, span),
        PreparedStep::Any {
            pred: StepFn1::Pair(pf),
            acc_var,
        } => emit_short_pred_body(pf.apply_pair(x, y), acc_var, true, done_var, tys, span),
        PreparedStep::CountBy {
            pred: StepFn1::Pair(pf),
            count_var,
        } => {
            let inc_val = add_int_one(count_var, tys, span);
            Expr::with_ty(
                ExprKind::If(
                    Box::new(pf.apply_pair(x, y)),
                    Box::new(tys.assign_block(count_var, inc_val, span)),
                    Box::new(tys.unit_expr(span)),
                ),
                span,
                tys.unit.clone(),
            )
        }
        PreparedStep::Length { count_var } => {
            let inc_val = add_int_one(count_var, tys, span);
            tys.assign_block(count_var, inc_val, span)
        }
        _ => emit_pair_tuple_fallback(steps, x, y, done_var, fresh, tys),
    }
}

pub(super) fn emit_zip_driver(
    z: ZipMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let (xs_val, ys_val) = if z.arg_first {
        let ys_val = hoist_non_atom(z.right, fresh, pre_stmts);
        let xs_val = hoist_non_atom(z.left, fresh, pre_stmts);
        (xs_val, ys_val)
    } else {
        let xs_val = hoist_non_atom(z.left, fresh, pre_stmts);
        let ys_val = hoist_non_atom(z.right, fresh, pre_stmts);
        (xs_val, ys_val)
    };
    emit_two_list_loop(
        xs_val,
        ys_val,
        z.left_elem_ty.as_ref(),
        z.right_elem_ty.as_ref(),
        ctx,
        fresh,
        pre_stmts,
        |x, y, fr| emit_pair_pipeline(ctx.prepared, x, y, ctx.done_var, fr, ctx.tys),
    )
}

pub(super) fn emit_zip_with_driver(
    zw: ZipWithMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let (xs_val, ys_val, func) = match (zw.af_xs, zw.af_f) {
        (false, false) => {
            let ys_val = hoist_non_atom(zw.right, fresh, pre_stmts);
            let func = Function2::of(zw.func, true, fresh, pre_stmts);
            let xs_val = hoist_non_atom(zw.left, fresh, pre_stmts);
            (xs_val, ys_val, func)
        }
        (true, false) => {
            let xs_val = hoist_non_atom(zw.left, fresh, pre_stmts);
            let ys_val = hoist_non_atom(zw.right, fresh, pre_stmts);
            let func = Function2::of(zw.func, true, fresh, pre_stmts);
            (xs_val, ys_val, func)
        }
        (false, true) => {
            let func = Function2::of(zw.func, true, fresh, pre_stmts);
            let ys_val = hoist_non_atom(zw.right, fresh, pre_stmts);
            let xs_val = hoist_non_atom(zw.left, fresh, pre_stmts);
            (xs_val, ys_val, func)
        }
        (true, true) => {
            let xs_val = hoist_non_atom(zw.left, fresh, pre_stmts);
            let func = Function2::of(zw.func, true, fresh, pre_stmts);
            let ys_val = hoist_non_atom(zw.right, fresh, pre_stmts);
            (xs_val, ys_val, func)
        }
    };
    let span = ctx.span;
    let out_elem_ty = zw.out_elem_ty;
    emit_two_list_loop(
        xs_val,
        ys_val,
        zw.left_elem_ty.as_ref(),
        zw.right_elem_ty.as_ref(),
        ctx,
        fresh,
        pre_stmts,
        |x, y, fr| {
            let combined = func.apply(x, y);
            let c_span = combined.span;
            let c_ty = combined.ty.clone().or_else(|| out_elem_ty.clone());
            let v = fresh_name(fr);
            let bt = c_ty.clone().map_or_default(|t| vec![(v.clone(), t)]);
            let local = Expr::with_ty(ExprKind::Local(v.clone()), c_span, c_ty);
            let next = emit_pipeline(ctx.prepared, local, ctx.done_var, fr, ctx.tys);
            Expr::with_ty(
                ExprKind::Block(
                    vec![Stmt::let_typed(Pat::Bind(v), bt, combined)],
                    Box::new(next),
                ),
                span,
                ctx.tys.unit.clone(),
            )
        },
    )
}
