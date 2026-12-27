//! Allocation-free loop driver emission for `Seq` iterators: inclusive ranges
//! (`Seq.range_to`), bounded infinite ranges (`Seq.from`), stateful `Seq.unfold`,
//! and singletons (`Seq.singleton`) (`#2561`).

use super::driver_views::{inc_int, not_var};
use super::producers::{SeqFromMatch, SeqRangeMatch, SeqSingleMatch, SeqUnfoldMatch};
use super::recognize::some_ctor;
use super::rewrite::hoist_non_atom;
use super::rewrite_driver::{DriverCtx, wrap_generate_or_scalar};
use super::rewrite_emit::emit_pipeline;
use crate::Known;
use crate::ir::{
    Arm, BinOp, Constructor, Expr, ExprKind, IrType, Lang, Pat, Rep, Span, Stmt, TypeRef,
};
use crate::opt::fuse::{Function, fresh_name};
use crate::opt::walk::applied;

/// Emits an overflow-safe inclusive `start..=end` loop (`Seq.range_to`).
///
/// Stops before incrementing when `i == end` so `end == i32::MAX` terminates
/// cleanly without signed wrap-around.
pub(super) fn emit_seq_range_inclusive_driver(
    rm: SeqRangeMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let s_val = hoist_non_atom(rm.start, fresh, pre_stmts);
    let e_val = hoist_non_atom(rm.until, fresh, pre_stmts);

    let i_var = fresh_name(fresh);
    let idx_expr = || Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());

    let own_done;
    let done_var = if let Some(d) = ctx.done_var {
        d
    } else {
        own_done = fresh_name(fresh);
        own_done.as_str()
    };
    let mut init_stmts = Vec::new();
    if ctx.done_var.is_none() {
        init_stmts.push(Stmt::Var {
            name: done_var.to_owned(),
            ty: tys.bool_ty.clone(),
            value: tys.bool_expr(false, span),
        });
    }
    init_stmts.push(Stmt::Var {
        name: i_var.clone(),
        ty: i_ty.clone(),
        value: s_val,
    });

    let pipe = emit_pipeline(ctx.prepared, idx_expr(), Some(done_var), fresh, tys);
    let at_end = Expr::with_ty(
        ExprKind::Binary(BinOp::Eq, Box::new(idx_expr()), Box::new(e_val.clone())),
        span,
        tys.bool_ty.clone(),
    );
    let advance = Expr::with_ty(
        ExprKind::If(
            Box::new(at_end),
            Box::new(tys.assign_block(done_var, tys.bool_expr(true, span), span)),
            Box::new(tys.assign_block(&i_var, inc_int(idx_expr(), tys, span), span)),
        ),
        span,
        tys.unit.clone(),
    );
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Expr(pipe), Stmt::Expr(advance)],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let le_cond = Expr::with_ty(
        ExprKind::Binary(BinOp::Le, Box::new(idx_expr()), Box::new(e_val)),
        span,
        tys.bool_ty.clone(),
    );
    let cond = Expr::with_ty(
        ExprKind::Binary(
            BinOp::And,
            Box::new(le_cond),
            Box::new(not_var(done_var, tys, span)),
        ),
        span,
        tys.bool_ty.clone(),
    );
    let loop_expr = Expr::with_ty(
        ExprKind::Loop {
            condition: Box::new(cond),
            body: Box::new(loop_body),
        },
        span,
        tys.unit.clone(),
    );
    let block = Expr::with_ty(
        ExprKind::Block(init_stmts, Box::new(loop_expr)),
        span,
        tys.unit.clone(),
    );
    wrap_generate_or_scalar(block, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

/// Emits a `Seq.from start` loop bounded by a downstream short-circuit `done_var`.
pub(super) fn emit_seq_from_driver(
    fm: SeqFromMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let i_ty = tys.int.clone();
    let s_val = hoist_non_atom(fm.start, fresh, pre_stmts);
    let i_var = fresh_name(fresh);
    let idx_expr = || Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone());
    let done_var = ctx.done_var.expect("Seq.from requires short-circuit done");

    let pipe = emit_pipeline(ctx.prepared, idx_expr(), Some(done_var), fresh, tys);
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![
                Stmt::Expr(pipe),
                Stmt::Assign(i_var.clone(), inc_int(idx_expr(), tys, span)),
            ],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let loop_expr = Expr::with_ty(
        ExprKind::Loop {
            condition: Box::new(not_var(done_var, tys, span)),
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
                value: s_val,
            }],
            Box::new(loop_expr),
        ),
        span,
        tys.unit.clone(),
    );
    wrap_generate_or_scalar(block, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

/// Emits a stateful `Seq.unfold step seed` iterator loop that stops immediately
/// on `None` or on any downstream short-circuit (`done = true`).
pub(super) fn emit_seq_unfold_driver(
    um: SeqUnfoldMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let step_fn = Function::of(um.step, true, fresh, pre_stmts);
    let seed_val = hoist_non_atom(um.seed, fresh, pre_stmts);
    let state_ty = um.state_ty.or_else(|| seed_val.ty.clone());
    let elem_ty = um.elem_ty;

    let state_var = fresh_name(fresh);
    let own_done;
    let done_var = if let Some(d) = ctx.done_var {
        d
    } else {
        own_done = fresh_name(fresh);
        own_done.as_str()
    };

    let mut init_stmts = Vec::new();
    if ctx.done_var.is_none() {
        init_stmts.push(Stmt::Var {
            name: done_var.to_owned(),
            ty: tys.bool_ty.clone(),
            value: tys.bool_expr(false, span),
        });
    }
    init_stmts.push(Stmt::Var {
        name: state_var.clone(),
        ty: state_ty.clone(),
        value: seed_val,
    });

    let cur_state = Expr::with_ty(ExprKind::Var(state_var.clone()), span, state_ty.clone());
    let next_opt = step_fn.apply(cur_state);

    let on_none = || tys.assign_block(done_var, tys.bool_expr(true, span), span);
    let step_body = if count_known_unfold_some(&next_opt, ctx.lang) == Some(1) {
        inline_unfold_step(
            &next_opt,
            &mut |elem_expr, next_expr| {
                let elem_name = fresh_name(fresh);
                let bt = elem_ty
                    .clone()
                    .or_else(|| elem_expr.ty.clone())
                    .map_or_default(|t| vec![(elem_name.clone(), t)]);
                let elem_local = Expr::with_ty(
                    ExprKind::Local(elem_name.clone()),
                    span,
                    elem_ty.clone().or_else(|| elem_expr.ty.clone()),
                );
                let pipe = emit_pipeline(ctx.prepared, elem_local, Some(done_var), fresh, tys);
                Expr::with_ty(
                    ExprKind::Block(
                        vec![
                            Stmt::let_typed(Pat::Bind(elem_name), bt, elem_expr),
                            Stmt::Assign(state_var.clone(), next_expr),
                            Stmt::Expr(pipe),
                        ],
                        Box::new(tys.unit_expr(span)),
                    ),
                    span,
                    tys.unit.clone(),
                )
            },
            &on_none,
            tys,
            ctx.lang,
        )
    } else {
        emit_unfold_match_step(
            next_opt,
            state_var,
            elem_ty,
            state_ty,
            done_var,
            on_none(),
            ctx,
            fresh,
        )
    };

    let loop_expr = Expr::with_ty(
        ExprKind::Loop {
            condition: Box::new(not_var(done_var, tys, span)),
            body: Box::new(step_body),
        },
        span,
        tys.unit.clone(),
    );
    let block = Expr::with_ty(
        ExprKind::Block(init_stmts, Box::new(loop_expr)),
        span,
        tys.unit.clone(),
    );
    wrap_generate_or_scalar(block, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "local helper for unfold fallback"
)]
fn emit_unfold_match_step(
    next_opt: Expr,
    state_var: String,
    elem_ty: Option<TypeRef>,
    state_ty: Option<TypeRef>,
    done_var: &str,
    on_none_expr: Expr,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let pair_ty = elem_ty
        .clone()
        .zip(state_ty.clone())
        .map(|(et, st)| TypeRef::new(IrType::Tuple(vec![et, st])));
    let some_con = some_ctor(ctx.lang, pair_ty.as_ref()).expect("checked Option/Some");
    let elem_name = fresh_name(fresh);
    let next_name = fresh_name(fresh);
    let mut bt = Vec::new();
    if let Some(et) = &elem_ty {
        bt.push((elem_name.clone(), et.clone()));
    }
    if let Some(st) = &state_ty {
        bt.push((next_name.clone(), st.clone()));
    }
    let elem_local = Expr::with_ty(ExprKind::Local(elem_name.clone()), span, elem_ty);
    let next_local = Expr::with_ty(ExprKind::Local(next_name.clone()), span, state_ty);
    let pipe = emit_pipeline(ctx.prepared, elem_local, Some(done_var), fresh, tys);
    let on_some = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Assign(state_var, next_local), Stmt::Expr(pipe)],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    Expr::with_ty(
        ExprKind::Match(
            Box::new(next_opt),
            vec![
                Arm {
                    pat: Pat::Con(
                        some_con,
                        vec![Pat::Tuple(vec![Pat::Bind(elem_name), Pat::Bind(next_name)])],
                    ),
                    binder_types: bt,
                    guard: None,
                    body: on_some,
                },
                Arm {
                    pat: Pat::Wild,
                    binder_types: Vec::new(),
                    guard: None,
                    body: on_none_expr,
                },
            ],
        ),
        span,
        tys.unit.clone(),
    )
}

/// Emits a zero-loop, zero-allocation singleton driver (`Seq.singleton x`).
pub(super) fn emit_single_driver(
    sm: SeqSingleMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let elem = hoist_non_atom(sm.elem, fresh, pre_stmts);
    let body = emit_pipeline(ctx.prepared, elem, ctx.done_var, fresh, tys);
    let guarded = match ctx.done_var {
        Some(d) if ctx.has_take => Expr::with_ty(
            ExprKind::If(
                Box::new(Expr::with_ty(
                    ExprKind::Var(d.to_owned()),
                    span,
                    tys.bool_ty.clone(),
                )),
                Box::new(tys.unit_expr(span)),
                Box::new(body),
            ),
            span,
            tys.unit.clone(),
        ),
        _ => body,
    };
    wrap_generate_or_scalar(guarded, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

/// Builds a `Prelude.None` constructor expression typed as `Option elem_ty`.
pub(super) fn none_expr(
    lang: &Known<'_>,
    elem_ty: Option<&TypeRef>,
    out_ty: Option<&TypeRef>,
    span: Span,
) -> Expr {
    let (opt_mod, opt_name) = lang.get(Lang::Option).expect("checked option");
    let (none_mod, none_name) = lang.get(Lang::None).expect("checked none");
    let type_args = elem_ty.cloned().into_iter().collect();
    let ctor = Constructor {
        module: none_mod.to_owned(),
        ty: opt_name.to_owned(),
        name: none_name.to_owned(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args,
    };
    let ty = out_ty.cloned().or_else(|| {
        elem_ty.map(|et| {
            TypeRef::new(IrType::Named {
                module: opt_mod.to_owned(),
                name: opt_name.to_owned(),
                args: vec![et.clone()],
            })
        })
    });
    Expr::with_ty(ExprKind::Con(ctor), span, ty)
}

/// Counts `Some((elem, next))` leaf branches when every leaf of `e` is either
/// `Some((elem, next))` or `None`, returning `None` if any leaf is opaque.
fn count_known_unfold_some(e: &Expr, lang: &Known<'_>) -> Option<usize> {
    match &e.kind {
        ExprKind::Block(_, tail) => count_known_unfold_some(tail, lang),
        ExprKind::If(_, t, f) => {
            Some(count_known_unfold_some(t, lang)? + count_known_unfold_some(f, lang)?)
        }
        ExprKind::Con(c) if lang.is(Lang::None, &c.module, &c.name) => Some(0),
        ExprKind::App { .. } => {
            let (c, args) = applied(e)?;
            if lang.is(Lang::Some, &c.module, &c.name)
                && args.len() == 1
                && matches!(&args[0].kind, ExprKind::Tuple(xs) if xs.len() == 2)
            {
                Some(1)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Rewrites a known `Some((elem, next))` / `None` unfold step directly into
/// scalar state updates and pipeline execution without allocating `Option` or
/// tuple wrappers.
fn inline_unfold_step(
    e: &Expr,
    on_some: &mut impl FnMut(Expr, Expr) -> Expr,
    on_none: &impl Fn() -> Expr,
    tys: &super::rewrite::ChainTypes,
    lang: &Known<'_>,
) -> Expr {
    let span = e.span;
    match &e.kind {
        ExprKind::Block(stmts, tail) => {
            let tail = inline_unfold_step(tail, on_some, on_none, tys, lang);
            Expr::with_ty(
                ExprKind::Block(stmts.clone(), Box::new(tail)),
                span,
                tys.unit.clone(),
            )
        }
        ExprKind::If(cond, t, f) => {
            let t = inline_unfold_step(t, on_some, on_none, tys, lang);
            let f = inline_unfold_step(f, on_some, on_none, tys, lang);
            Expr::with_ty(
                ExprKind::If(cond.clone(), Box::new(t), Box::new(f)),
                span,
                tys.unit.clone(),
            )
        }
        ExprKind::Con(c) if lang.is(Lang::None, &c.module, &c.name) => on_none(),
        ExprKind::App { arg, .. } => {
            let ExprKind::Tuple(pair) = &arg.kind else {
                unreachable!("verified Some((elem, next)) in count_known_unfold_some")
            };
            on_some(pair[0].clone(), pair[1].clone())
        }
        _ => unreachable!("verified unfold step shape in count_known_unfold_some"),
    }
}
