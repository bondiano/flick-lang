//! Allocation-free scalar loop driver emission for contiguous `Bytes` and
//! `OwnedArray` / `Slice` views (`#2561`).

use super::producers::{BytesMatch, OwnedArrayMatch};
use super::rewrite::{ChainTypes, hoist_non_atom};
use super::rewrite_driver::{DriverCtx, wrap_generate_or_scalar};
use super::rewrite_emit::emit_pipeline;
use crate::ir::{Arith, BinOp, Expr, ExprKind, IrType, Lang, Num, Pat, Span, Stage, Stmt, TypeRef};
use crate::opt::fuse::fresh_name;

/// Emits a single-pass `0..Bytes.length bs` scalar byte loop reading elements
/// via `Bytes.get_proven i bs` (zero `List Int` or `Option` allocation).
pub(super) fn emit_bytes_driver(
    bm: BytesMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let bs_val = hoist_non_atom(bm.source, fresh, pre_stmts);

    let (len_mod, len_name) = ctx
        .lang
        .get(Lang::BytesLength)
        .expect("checked bytes_length");
    let (get_mod, get_name) = ctx
        .lang
        .get(Lang::BytesGetProven)
        .expect("checked bytes_get_proven");

    let len_call = emit_bytes_len_call(len_mod, len_name, &bs_val, i_ty.as_ref(), span);
    let len_local = hoist_non_atom(len_call, fresh, pre_stmts);

    let i_var = fresh_name(fresh);
    let idx_expr = Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());
    let byte_expr = emit_bytes_get_call(get_mod, get_name, idx_expr, bs_val, i_ty.as_ref(), span);
    emit_indexed_loop(i_var, len_local, byte_expr, i_ty, ctx, fresh)
}

fn emit_bytes_len_call(
    len_mod: &str,
    len_name: &str,
    bs_val: &Expr,
    i_ty: Option<&TypeRef>,
    span: Span,
) -> Expr {
    let len_fn_ty = bs_val.ty.as_ref().zip(i_ty).map(|(bt, it)| {
        TypeRef::new(IrType::Fun {
            param: bt.clone(),
            stage: Stage::Pure,
            result: it.clone(),
        })
    });
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(
                ExprKind::Global {
                    module: len_mod.to_owned(),
                    name: len_name.to_owned(),
                    type_args: Vec::new(),
                },
                span,
                len_fn_ty,
            )),
            arg: Box::new(bs_val.clone()),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        i_ty.cloned(),
    )
}

fn emit_bytes_get_call(
    get_mod: &str,
    get_name: &str,
    idx: Expr,
    bs_val: Expr,
    i_ty: Option<&TypeRef>,
    span: Span,
) -> Expr {
    let get_mid_ty = bs_val.ty.as_ref().zip(i_ty).map(|(bt, it)| {
        TypeRef::new(IrType::Fun {
            param: bt.clone(),
            stage: Stage::Pure,
            result: it.clone(),
        })
    });
    let get_fn_ty = i_ty.zip(get_mid_ty.as_ref()).map(|(it, mt)| {
        TypeRef::new(IrType::Fun {
            param: it.clone(),
            stage: Stage::Pure,
            result: mt.clone(),
        })
    });
    let get_head = Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(
                ExprKind::Global {
                    module: get_mod.to_owned(),
                    name: get_name.to_owned(),
                    type_args: Vec::new(),
                },
                span,
                get_fn_ty,
            )),
            arg: Box::new(idx),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        get_mid_ty,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(get_head),
            arg: Box::new(bs_val),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        i_ty.cloned(),
    )
}

/// Emits a single-pass `0..raw_slice_length sl` loop reading elements directly
/// via `OwnedArray.Core.raw_slice_get sl i` (zero intermediate `List` allocation).
pub(super) fn emit_owned_array_driver(
    oa: OwnedArrayMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let elem_ty = oa.elem_ty.clone();
    let call_stage = if oa.stage == Stage::Pure {
        Stage::Runtime
    } else {
        oa.stage
    };
    let type_args = match (&oa.region_ty, &elem_ty) {
        (Some(rt), Some(et)) => vec![rt.clone(), et.clone()],
        (None, Some(et)) => vec![et.clone()],
        _ => Vec::new(),
    };
    let slice_ty = elem_ty.as_ref().map(|et| {
        let args = match &oa.region_ty {
            Some(rt) => vec![rt.clone(), et.clone()],
            None => vec![et.clone()],
        };
        TypeRef::new(IrType::Named {
            module: "OwnedArray.Core".to_owned(),
            name: "Slice".to_owned(),
            args,
        })
    });

    let sl_val = if oa.is_slice {
        hoist_non_atom(oa.source, fresh, pre_stmts)
    } else {
        emit_owned_as_slice(
            oa.source,
            slice_ty.as_ref(),
            &type_args,
            call_stage,
            span,
            fresh,
            pre_stmts,
        )
    };

    let sl_ty_for_calls = sl_val.ty.clone().or(slice_ty);
    let len_call = emit_slice_len_call(
        &sl_val,
        sl_ty_for_calls.as_ref(),
        i_ty.as_ref(),
        &type_args,
        call_stage,
        span,
    );
    let len_local = hoist_non_atom(len_call, fresh, pre_stmts);

    let i_var = fresh_name(fresh);
    let idx_expr = Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());
    let elem_load = emit_slice_get_call(
        sl_val,
        sl_ty_for_calls.as_ref(),
        idx_expr,
        i_ty.as_ref(),
        elem_ty.as_ref(),
        type_args,
        call_stage,
        span,
    );
    emit_indexed_loop(i_var, len_local, elem_load, elem_ty, ctx, fresh)
}

fn emit_indexed_loop(
    i_var: String,
    len_local: Expr,
    elem_load: Expr,
    elem_ty: Option<TypeRef>,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let idx_expr = || Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());

    let x_name = fresh_name(fresh);
    let x_bt = elem_ty
        .clone()
        .map_or_default(|t| vec![(x_name.clone(), t)]);
    let x_local = Expr::with_ty(ExprKind::Local(x_name.clone()), span, elem_ty);
    let pipe = emit_pipeline(ctx.prepared, x_local, ctx.done_var, fresh, tys);
    let next_i = inc_int(idx_expr(), tys, span);
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(Pat::Bind(x_name), x_bt, elem_load),
                Stmt::Expr(pipe),
                Stmt::Assign(i_var.clone(), next_i),
            ],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let cond = lt_and_not_done(idx_expr(), len_local, ctx.done_var, tys, span);
    let loop_expr = Expr::with_ty(
        ExprKind::Loop {
            condition: Box::new(cond),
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

fn emit_owned_as_slice(
    source: Expr,
    slice_ty: Option<&TypeRef>,
    type_args: &[TypeRef],
    call_stage: Stage,
    span: Span,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let arr_val = hoist_non_atom(source, fresh, pre_stmts);
    let pair_ty = slice_ty
        .zip(arr_val.ty.as_ref())
        .map(|(st, at)| TypeRef::new(IrType::Tuple(vec![st.clone(), at.clone()])));
    let as_slice_fn_ty = arr_val.ty.as_ref().zip(pair_ty.as_ref()).map(|(at, pt)| {
        TypeRef::new(IrType::Fun {
            param: at.clone(),
            stage: call_stage,
            result: pt.clone(),
        })
    });
    let as_slice_call = Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(
                ExprKind::Global {
                    module: "OwnedArray.Core".to_owned(),
                    name: "raw_as_slice".to_owned(),
                    type_args: type_args.to_vec(),
                },
                span,
                as_slice_fn_ty,
            )),
            arg: Box::new(arr_val),
            stage: call_stage,
            arg_first: false,
        },
        span,
        pair_ty,
    );
    let sl_name = fresh_name(fresh);
    let sl_bt = slice_ty
        .cloned()
        .map_or_default(|t| vec![(sl_name.clone(), t)]);
    pre_stmts.push(Stmt::let_typed(
        Pat::Tuple(vec![Pat::Bind(sl_name.clone()), Pat::Wild]),
        sl_bt,
        as_slice_call,
    ));
    Expr::with_ty(ExprKind::Local(sl_name), span, slice_ty.cloned())
}

fn emit_slice_len_call(
    sl_val: &Expr,
    sl_ty: Option<&TypeRef>,
    i_ty: Option<&TypeRef>,
    type_args: &[TypeRef],
    call_stage: Stage,
    span: Span,
) -> Expr {
    let len_fn_ty = sl_ty.zip(i_ty).map(|(st, it)| {
        TypeRef::new(IrType::Fun {
            param: st.clone(),
            stage: call_stage,
            result: it.clone(),
        })
    });
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(
                ExprKind::Global {
                    module: "OwnedArray.Core".to_owned(),
                    name: "raw_slice_length".to_owned(),
                    type_args: type_args.to_vec(),
                },
                span,
                len_fn_ty,
            )),
            arg: Box::new(sl_val.clone()),
            stage: call_stage,
            arg_first: false,
        },
        span,
        i_ty.cloned(),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "local helper for slice element load"
)]
fn emit_slice_get_call(
    sl_val: Expr,
    sl_ty: Option<&TypeRef>,
    idx: Expr,
    i_ty: Option<&TypeRef>,
    elem_ty: Option<&TypeRef>,
    type_args: Vec<TypeRef>,
    call_stage: Stage,
    span: Span,
) -> Expr {
    let get_mid_ty = i_ty.zip(elem_ty).map(|(it, et)| {
        TypeRef::new(IrType::Fun {
            param: it.clone(),
            stage: call_stage,
            result: et.clone(),
        })
    });
    let get_fn_ty = sl_ty.zip(get_mid_ty.as_ref()).map(|(st, mt)| {
        TypeRef::new(IrType::Fun {
            param: st.clone(),
            stage: Stage::Pure,
            result: mt.clone(),
        })
    });
    let get_head = Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::with_ty(
                ExprKind::Global {
                    module: "OwnedArray.Core".to_owned(),
                    name: "raw_slice_get".to_owned(),
                    type_args,
                },
                span,
                get_fn_ty,
            )),
            arg: Box::new(sl_val),
            stage: Stage::Pure,
            arg_first: false,
        },
        span,
        get_mid_ty,
    );
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(get_head),
            arg: Box::new(idx),
            stage: call_stage,
            arg_first: false,
        },
        span,
        elem_ty.cloned(),
    )
}

pub(super) fn inc_int(idx: Expr, tys: &ChainTypes, span: Span) -> Expr {
    Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(idx),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        tys.int.clone(),
    )
}

pub(super) fn not_var(name: &str, tys: &ChainTypes, span: Span) -> Expr {
    Expr::with_ty(
        ExprKind::Not(Box::new(Expr::with_ty(
            ExprKind::Var(name.to_owned()),
            span,
            tys.bool_ty.clone(),
        ))),
        span,
        tys.bool_ty.clone(),
    )
}

pub(super) fn lt_and_not_done(
    idx: Expr,
    limit: Expr,
    done_var: Option<&str>,
    tys: &ChainTypes,
    span: Span,
) -> Expr {
    let lt = Expr::with_ty(
        ExprKind::Binary(BinOp::Lt, Box::new(idx), Box::new(limit)),
        span,
        tys.bool_ty.clone(),
    );
    match done_var {
        Some(d) => Expr::with_ty(
            ExprKind::Binary(BinOp::And, Box::new(lt), Box::new(not_var(d, tys, span))),
            span,
            tys.bool_ty.clone(),
        ),
        None => lt,
    }
}
