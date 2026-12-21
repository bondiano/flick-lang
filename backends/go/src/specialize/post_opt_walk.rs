//! Expression, match, and block traversal for [`super::post_opt`].

use flick_ir::{Arm, Expr, ExprKind, Pat, Span, Stmt, TypeRef};

use super::post_opt::{RewriteEnv, RewriteState, rewrite_app};
use super::post_opt_fuse::{is_renamable_expr, make_clean_block, simplify_match};

pub(super) fn rewrite_expr(e: &Expr, env: &RewriteEnv<'_>, state: &mut RewriteState) -> Expr {
    let span = e.span;
    let ty = e.ty.clone();
    let sub_env = env.sub();
    let kind = match &e.kind {
        ExprKind::Lambda { params, body } => {
            let mut inner_env = env.sub();
            let mut bs = Vec::new();
            for p in params {
                p.pat.binders(&mut bs);
            }
            for b in bs {
                inner_env.local_lambdas.remove(b);
            }
            ExprKind::Lambda {
                params: params.clone(),
                body: Box::new(rewrite_expr(body, &inner_env, state)),
            }
        }
        ExprKind::Block(stmts, tail) => return rewrite_block(stmts, tail, env, (span, ty), state),
        ExprKind::If(c, t, f) => ExprKind::If(
            Box::new(rewrite_expr(c, &sub_env, state)),
            Box::new(rewrite_expr(t, env, state)),
            Box::new(rewrite_expr(f, env, state)),
        ),
        ExprKind::Match(scrut, arms) => return rewrite_match(scrut, arms, env, (span, ty), state),
        ExprKind::Record(fields) => ExprKind::Record(
            fields
                .iter()
                .map(|(l, v)| (l.clone(), rewrite_expr(v, &sub_env, state)))
                .collect(),
        ),
        ExprKind::Update(base, fields) => ExprKind::Update(
            Box::new(rewrite_expr(base, &sub_env, state)),
            fields
                .iter()
                .map(|(l, v)| (l.clone(), rewrite_expr(v, &sub_env, state)))
                .collect(),
        ),
        ExprKind::RecordOverlay(l, r) => ExprKind::RecordOverlay(
            Box::new(rewrite_expr(l, &sub_env, state)),
            Box::new(rewrite_expr(r, &sub_env, state)),
        ),
        ExprKind::Tuple(items) => ExprKind::Tuple(
            items
                .iter()
                .map(|v| rewrite_expr(v, &sub_env, state))
                .collect(),
        ),
        ExprKind::List(items) => ExprKind::List(
            items
                .iter()
                .map(|v| rewrite_expr(v, &sub_env, state))
                .collect(),
        ),
        ExprKind::Field(r, lbl) => {
            ExprKind::Field(Box::new(rewrite_expr(r, &sub_env, state)), lbl.clone())
        }
        ExprKind::Binary(op, l, r) => {
            let mut spine = vec![(span, ty, *op, r.as_ref())];
            let mut cur = l.as_ref();
            while let ExprKind::Binary(inner_op, inner_l, inner_r) = &cur.kind {
                spine.push((cur.span, cur.ty.clone(), *inner_op, inner_r.as_ref()));
                cur = inner_l.as_ref();
            }
            let mut acc = rewrite_expr(cur, &sub_env, state);
            while let Some((sp, t, bop, rhs)) = spine.pop() {
                let rhs_rewritten = rewrite_expr(rhs, &sub_env, state);
                acc = Expr {
                    kind: ExprKind::Binary(bop, Box::new(acc), Box::new(rhs_rewritten)),
                    span: sp,
                    ty: t,
                };
            }
            return acc;
        }
        ExprKind::App { .. } => return rewrite_app(e, env, state),
        _ => return rewrite_other_expr(e, env, &sub_env, state),
    };
    Expr { kind, span, ty }
}

fn rewrite_other_expr(
    e: &Expr,
    env: &RewriteEnv<'_>,
    sub_env: &RewriteEnv<'_>,
    state: &mut RewriteState,
) -> Expr {
    let span = e.span;
    let ty = e.ty.clone();
    let kind = match &e.kind {
        ExprKind::Not(x) => ExprKind::Not(Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Neg(n, x) => ExprKind::Neg(*n, Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Ignore(x) => ExprKind::Ignore(Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Unwrap(x) => ExprKind::Unwrap(Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Await(x) => ExprKind::Await(Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Task(x) => ExprKind::Task(Box::new(rewrite_expr(x, sub_env, state))),
        ExprKind::Within(o, x) => {
            ExprKind::Within(o.clone(), Box::new(rewrite_expr(x, sub_env, state)))
        }
        ExprKind::WithOwnerEvidence(o, x) => ExprKind::WithOwnerEvidence(
            Box::new(rewrite_expr(o, sub_env, state)),
            Box::new(rewrite_expr(x, sub_env, state)),
        ),
        ExprKind::Lift(x, how) => {
            ExprKind::Lift(Box::new(rewrite_expr(x, sub_env, state)), how.clone())
        }
        ExprKind::Dicts(x, ds) => {
            ExprKind::Dicts(Box::new(rewrite_expr(x, sub_env, state)), ds.clone())
        }
        ExprKind::Abstract(shown, x) => {
            ExprKind::Abstract(shown.clone(), Box::new(rewrite_expr(x, sub_env, state)))
        }
        ExprKind::Loop { condition, body } => ExprKind::Loop {
            condition: Box::new(rewrite_expr(condition, sub_env, state)),
            body: Box::new(rewrite_expr(body, sub_env, state)),
        },
        ExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } => ExprKind::ControlLoop {
            id: id.clone(),
            condition: condition
                .as_ref()
                .map(|c| Box::new(rewrite_expr(c, sub_env, state))),
            body: Box::new(rewrite_expr(body, sub_env, state)),
            iterable: *iterable,
        },
        ExprKind::LoopExit { id, value } => ExprKind::LoopExit {
            id: id.clone(),
            value: value
                .as_ref()
                .map(|v| Box::new(rewrite_expr(v, sub_env, state))),
        },
        ExprKind::Generate {
            body,
            strict,
            sync,
            limit,
        } => ExprKind::Generate {
            body: Box::new(rewrite_expr(body, sub_env, state)),
            strict: *strict,
            sync: *sync,
            limit: limit
                .as_ref()
                .map(|l| Box::new(rewrite_expr(l, sub_env, state))),
        },
        ExprKind::Each {
            stop,
            pat,
            binder_types,
            source,
            body,
        } => {
            let mut body_env = env.sub();
            let mut bs = Vec::new();
            pat.binders(&mut bs);
            for b in bs {
                body_env.local_lambdas.remove(b);
            }
            ExprKind::Each {
                stop: stop
                    .as_ref()
                    .map(|s| Box::new(rewrite_expr(s, sub_env, state))),
                pat: pat.clone(),
                binder_types: binder_types.clone(),
                source: Box::new(rewrite_expr(source, sub_env, state)),
                body: Box::new(rewrite_expr(body, &body_env, state)),
            }
        }
        ExprKind::Yield(x) => ExprKind::Yield(Box::new(rewrite_expr(x, sub_env, state))),
        _ => return e.clone(),
    };
    Expr { kind, span, ty }
}

fn rewrite_match(
    scrut: &Expr,
    arms: &[Arm],
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    state: &mut RewriteState,
) -> Expr {
    let mut scrut_env = env.sub();
    scrut_env.in_scrutinee = true;
    let new_scrut = rewrite_expr(scrut, &scrut_env, state);
    let new_arms: Vec<Arm> = arms
        .iter()
        .map(|a| {
            let mut arm_body_env = env.clone_env();
            let mut arm_guard_env = env.sub();
            let mut bs = Vec::new();
            a.pat.binders(&mut bs);
            for b in bs {
                arm_body_env.local_lambdas.remove(b);
                arm_guard_env.local_lambdas.remove(b);
            }
            Arm {
                pat: a.pat.clone(),
                binder_types: a.binder_types.clone(),
                guard: a
                    .guard
                    .as_ref()
                    .map(|g| rewrite_expr(g, &arm_guard_env, state)),
                body: rewrite_expr(&a.body, &arm_body_env, state),
            }
        })
        .collect();
    simplify_match(new_scrut, new_arms, span, ty, &mut state.counter)
}

fn rewrite_block(
    stmts: &[Stmt],
    tail: &Expr,
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    state: &mut RewriteState,
) -> Expr {
    let mut cur_lambdas = env.local_lambdas.clone();
    let mut out_stmts = Vec::with_capacity(stmts.len());
    let mut i = 0;
    while i < stmts.len() {
        if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
            let mut end = i + 1;
            while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                end += 1;
            }
            for s in &stmts[i..end] {
                if let Stmt::Fun { name, .. } = s {
                    cur_lambdas.remove(name);
                }
            }
            let sub_env = env.with_lambdas(false, cur_lambdas.clone());
            for s in &stmts[i..end] {
                out_stmts.push(rewrite_fun_stmt(s, &sub_env, state));
            }
            i = end;
            continue;
        }
        let s = &stmts[i];
        let sub_env = env.with_lambdas(false, cur_lambdas.clone());
        match s {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let rw_val = rewrite_expr(value, &sub_env, state);
                let mut bs = Vec::new();
                pat.binders(&mut bs);
                for b in bs {
                    cur_lambdas.remove(b);
                }
                if !env.tiny_only
                    && let Pat::Bind(name) = pat
                    && matches!(rw_val.kind, ExprKind::Lambda { .. })
                    && is_renamable_expr(&rw_val)
                {
                    cur_lambdas.insert(name.clone(), rw_val.clone());
                }
                out_stmts.push(Stmt::Let {
                    pat: pat.clone(),
                    binder_types: binder_types.clone(),
                    value: rw_val,
                });
            }
            Stmt::Var {
                name,
                ty: vt,
                value,
            } => {
                let rw_val = rewrite_expr(value, &sub_env, state);
                cur_lambdas.remove(name);
                out_stmts.push(Stmt::Var {
                    name: name.clone(),
                    ty: vt.clone(),
                    value: rw_val,
                });
            }
            Stmt::Assign(name, value) => out_stmts.push(Stmt::Assign(
                name.clone(),
                rewrite_expr(value, &sub_env, state),
            )),
            Stmt::Expr(v) => out_stmts.push(Stmt::Expr(rewrite_expr(v, &sub_env, state))),
            Stmt::Fun { name, .. } => {
                out_stmts.push(rewrite_fun_stmt(s, &sub_env, state));
                cur_lambdas.remove(name);
            }
        }
        i += 1;
    }
    let tail_env = env.with_lambdas(env.in_scrutinee, cur_lambdas);
    let new_tail = rewrite_expr(tail, &tail_env, state);
    make_clean_block(out_stmts, new_tail, span, ty)
}

fn rewrite_fun_stmt(s: &Stmt, env: &RewriteEnv<'_>, state: &mut RewriteState) -> Stmt {
    let Stmt::Fun {
        name,
        rec,
        type_params,
        dicts,
        dict_constraints,
        ty,
        value,
    } = s
    else {
        unreachable!("rewrite_fun_stmt called on non-Fun stmt");
    };
    Stmt::Fun {
        name: name.clone(),
        rec: *rec,
        type_params: type_params.clone(),
        dicts: dicts.clone(),
        dict_constraints: dict_constraints.clone(),
        ty: ty.clone(),
        value: rewrite_expr(value, env, state),
    }
}
