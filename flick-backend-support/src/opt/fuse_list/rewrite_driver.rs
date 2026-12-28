//! Driver emission (`Range`, `Other`, `Gen`) for a prepared fused `List`
//! pipeline.

use std::mem;

use super::producers::ListInitMatch;
use super::recognize::list_elem_ty;
use super::rewrite::PreparedStep;
use super::rewrite_emit::emit_pipeline;
use super::zip::StepFn1;
use crate::Known;
use crate::ir::{Arith, BinOp, Expr, ExprKind, IrType, Lang, Lit, Num, Pat, Span, Stmt, TypeRef};
use crate::opt::fuse::{fresh_name, map_yields, yields};

pub(super) struct ChainTypes {
    pub(super) int: Option<TypeRef>,
    pub(super) bool_ty: Option<TypeRef>,
    pub(super) unit: Option<TypeRef>,
}

impl ChainTypes {
    pub(super) fn from_lang(lang: &Known<'_>, typed: bool) -> Self {
        if !typed {
            return Self {
                int: None,
                bool_ty: None,
                unit: None,
            };
        }
        let named = |role: Lang| -> Option<TypeRef> {
            lang.get(role).map(|(m, n)| {
                TypeRef::new(IrType::Named {
                    module: m.to_owned(),
                    name: n.to_owned(),
                    args: Vec::new(),
                })
            })
        };
        Self {
            int: named(Lang::Int),
            bool_ty: named(Lang::Bool),
            unit: named(Lang::Unit),
        }
    }

    pub(super) fn unit_expr(&self, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Unit), span, self.unit.clone())
    }

    pub(super) fn bool_expr(&self, b: bool, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Bool(b)), span, self.bool_ty.clone())
    }

    pub(super) fn int_expr(&self, n: i32, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Int(n)), span, self.int.clone())
    }

    pub(super) fn assign_block(&self, name: &str, value: Expr, span: Span) -> Expr {
        Expr::with_ty(
            ExprKind::Block(
                vec![Stmt::Assign(name.to_owned(), value)],
                Box::new(self.unit_expr(span)),
            ),
            span,
            self.unit.clone(),
        )
    }
}

pub(super) fn hoist_non_atom(expr: Expr, fresh: &mut usize, hoisted: &mut Vec<Stmt>) -> Expr {
    if matches!(expr.kind, ExprKind::Lit(_) | ExprKind::Local(_)) {
        return expr;
    }
    let name = fresh_name(fresh);
    let span = expr.span;
    let ty = expr.ty.clone();
    let bt = ty.clone().map_or_default(|t| vec![(name.clone(), t)]);
    hoisted.push(Stmt::let_typed(Pat::Bind(name.clone()), bt, expr));
    Expr::with_ty(ExprKind::Local(name), span, ty)
}

pub(super) struct DriverCtx<'a> {
    pub(super) prepared: &'a [PreparedStep],
    pub(super) done_var: Option<&'a str>,
    pub(super) has_take: bool,
    pub(super) is_scalar: bool,
    pub(super) out_ty: &'a Option<TypeRef>,
    pub(super) span: Span,
    pub(super) tys: &'a ChainTypes,
    pub(super) lang: &'a Known<'a>,
}

pub(super) fn init_done_var(
    rem_vars: &[String],
    span: Span,
    fresh: &mut usize,
    tys: &ChainTypes,
    state_vars: &mut Vec<Stmt>,
) -> String {
    let d = fresh_name(fresh);
    let init_done = if rem_vars.is_empty() {
        tys.bool_expr(false, span)
    } else {
        let mut cond: Option<Expr> = None;
        for rv in rem_vars {
            let cmp = Expr::with_ty(
                ExprKind::Binary(
                    BinOp::Le,
                    Box::new(Expr::with_ty(
                        ExprKind::Var(rv.clone()),
                        span,
                        tys.int.clone(),
                    )),
                    Box::new(tys.int_expr(0, span)),
                ),
                span,
                tys.bool_ty.clone(),
            );
            cond = Some(match cond {
                None => cmp,
                Some(prev) => Expr::with_ty(
                    ExprKind::Binary(BinOp::Or, Box::new(prev), Box::new(cmp)),
                    span,
                    tys.bool_ty.clone(),
                ),
            });
        }
        cond.expect("rem_vars non-empty")
    };
    state_vars.push(Stmt::Var {
        name: d.clone(),
        ty: tys.bool_ty.clone(),
        value: init_done,
    });
    d
}

fn attach_stop_to_eaches(e: &mut Expr, done_name: &str, bool_ty: Option<&TypeRef>) {
    match &mut e.kind {
        ExprKind::Each { stop, body, .. } => {
            if stop.is_none() {
                *stop = Some(Box::new(Expr::with_ty(
                    ExprKind::Var(done_name.to_owned()),
                    e.span,
                    bool_ty.cloned(),
                )));
            }
            attach_stop_to_eaches(body, done_name, bool_ty);
        }
        ExprKind::Generate { .. } | ExprKind::Lambda { .. } => {}
        _ => e.each_child_mut(&mut |c| attach_stop_to_eaches(c, done_name, bool_ty)),
    }
}

fn wrap_if_done(done_var: &str, inner: Expr, span: Span, tys: &ChainTypes) -> Expr {
    Expr::with_ty(
        ExprKind::If(
            Box::new(Expr::with_ty(
                ExprKind::Var(done_var.to_owned()),
                span,
                tys.bool_ty.clone(),
            )),
            Box::new(tys.unit_expr(span)),
            Box::new(inner),
        ),
        span,
        tys.unit.clone(),
    )
}

pub(super) fn wrap_generate_or_scalar(
    body: Expr,
    is_scalar: bool,
    out_ty: Option<&TypeRef>,
    span: Span,
) -> Expr {
    if is_scalar {
        body
    } else {
        Expr::with_ty(
            ExprKind::Generate {
                body: Box::new(body),
                strict: true,
                sync: false,
                limit: None,
            },
            span,
            out_ty.cloned(),
        )
    }
}

pub(super) fn emit_list_init_driver(
    im: ListInitMatch,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let n_val = hoist_non_atom(im.count, fresh, pre_stmts);
    let init_fn = StepFn1::of(im.func, true, false, fresh, pre_stmts);
    let i_var = fresh_name(fresh);
    let i_ty = tys.int.clone();
    let elem = init_fn.apply(Expr::with_ty(
        ExprKind::Var(i_var.clone()),
        span,
        i_ty.clone(),
    ));
    let step_body = emit_pipeline(ctx.prepared, elem, ctx.done_var, fresh, tys);
    let next_i = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(Expr::with_ty(
                ExprKind::Var(i_var.clone()),
                span,
                i_ty.clone(),
            )),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        i_ty.clone(),
    );
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Expr(step_body), Stmt::Assign(i_var.clone(), next_i)],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let lt_cond = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Lt,
            Box::new(Expr::with_ty(
                ExprKind::Var(i_var.clone()),
                span,
                i_ty.clone(),
            )),
            Box::new(n_val),
        ),
        span,
        tys.bool_ty.clone(),
    );
    let loop_cond = if let Some(d) = ctx.done_var {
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
    } else {
        lt_cond
    };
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

pub(super) fn emit_range_driver(
    start: Expr,
    until: Expr,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let s_val = hoist_non_atom(start, fresh, pre_stmts);
    let u_val = hoist_non_atom(until, fresh, pre_stmts);
    let i_var = fresh_name(fresh);
    let i_ty = tys.int.clone();
    let step_body = emit_pipeline(
        ctx.prepared,
        Expr::with_ty(ExprKind::Var(i_var.clone()), span, i_ty.clone()),
        ctx.done_var,
        fresh,
        tys,
    );
    let next_i = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(Expr::with_ty(
                ExprKind::Var(i_var.clone()),
                span,
                i_ty.clone(),
            )),
            Box::new(tys.int_expr(1, span)),
        ),
        span,
        i_ty.clone(),
    );
    let loop_body = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Expr(step_body), Stmt::Assign(i_var.clone(), next_i)],
            Box::new(tys.unit_expr(span)),
        ),
        span,
        tys.unit.clone(),
    );
    let lt_cond = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Lt,
            Box::new(Expr::with_ty(
                ExprKind::Var(i_var.clone()),
                span,
                i_ty.clone(),
            )),
            Box::new(u_val),
        ),
        span,
        tys.bool_ty.clone(),
    );
    let loop_cond = if let Some(d) = ctx.done_var {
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
    } else {
        lt_cond
    };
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
                value: s_val,
            }],
            Box::new(loop_expr),
        ),
        span,
        tys.unit.clone(),
    );
    wrap_generate_or_scalar(block, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

pub(super) fn emit_other_driver(
    src: Expr,
    ctx: &DriverCtx<'_>,
    fresh: &mut usize,
    pre_stmts: &mut Vec<Stmt>,
) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let elem_ty = list_elem_ty(src.ty.as_ref(), ctx.lang);
    let src_val = hoist_non_atom(src, fresh, pre_stmts);
    let elem_name = fresh_name(fresh);
    let bt = elem_ty
        .clone()
        .map_or_default(|t| vec![(elem_name.clone(), t)]);
    let elem_ref = Expr::with_ty(ExprKind::Local(elem_name.clone()), span, elem_ty);
    let body = emit_pipeline(ctx.prepared, elem_ref, ctx.done_var, fresh, tys);
    let stop = ctx.done_var.map(|d| {
        Box::new(Expr::with_ty(
            ExprKind::Var(d.to_owned()),
            span,
            tys.bool_ty.clone(),
        ))
    });
    let each_expr = Expr::with_ty(
        ExprKind::Each {
            stop,
            pat: Pat::Bind(elem_name),
            binder_types: bt,
            source: Box::new(src_val),
            body: Box::new(body),
        },
        span,
        tys.unit.clone(),
    );
    let guarded = match ctx.done_var {
        Some(d) if ctx.has_take => wrap_if_done(d, each_expr, span, tys),
        _ => each_expr,
    };
    wrap_generate_or_scalar(guarded, ctx.is_scalar, ctx.out_ty.as_ref(), span)
}

pub(super) fn emit_gen_driver(mut gen_expr: Expr, ctx: &DriverCtx<'_>, fresh: &mut usize) -> Expr {
    let span = ctx.span;
    let tys = ctx.tys;
    let ExprKind::Generate { body, .. } = &mut gen_expr.kind else {
        unreachable!("Producer::Gen always holds Generate")
    };
    let multi_yield = yields(body) != 1;
    if let Some(d) = ctx.done_var {
        attach_stop_to_eaches(body, d, tys.bool_ty.as_ref());
    }
    map_yields(body, &mut |value| {
        let inner = emit_pipeline(ctx.prepared, value, ctx.done_var, fresh, tys);
        match ctx.done_var {
            Some(d) if multi_yield => wrap_if_done(d, inner, span, tys),
            _ => inner,
        }
    });
    if ctx.is_scalar {
        let gen_body = mem::replace(&mut **body, tys.unit_expr(span));
        match ctx.done_var {
            Some(d) if ctx.has_take => wrap_if_done(d, gen_body, span, tys),
            _ => gen_body,
        }
    } else {
        if let ExprKind::Generate { strict, .. } = &mut gen_expr.kind {
            *strict = true;
        }
        gen_expr.ty.clone_from(ctx.out_ty);
        if ctx.has_take
            && let Some(d) = ctx.done_var
        {
            let ExprKind::Generate { body, .. } = &mut gen_expr.kind else {
                unreachable!("Producer::Gen always holds Generate")
            };
            let wrapped = mem::replace(&mut **body, tys.unit_expr(span));
            **body = wrap_if_done(d, wrapped, span, tys);
        }
        gen_expr
    }
}
