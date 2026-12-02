//! Fast post-specialization simplifier for newly materialized `$s_`/`$m_`
//! definitions in built-in modules (`#1049`).
//!
//! Runs directly on the `staged` specialized definitions in `O(|staged|)` time
//! without rescanning untouched program modules: inlines small specialized
//! combinator wrappers (`Result.bind$s_`, `Result.map_err$s_`,
//! `Optic.replace_result$s_`), beta-reduces callback lambdas, and fuses
//! `Match`-of-`Match` and `Match`-of-constructor trees.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Arm, Expr, ExprKind, Item, ItemKind, Param, Pat, Span, Stage, Stmt, TypeRef};

use super::post_opt_fuse::{
    alpha_instantiate, is_renamable_expr, make_clean_block, simplify_match,
};

const MAX_CALLEE_NODES: usize = 28;
const MAX_CALLER_NODES: usize = 128;
const ALWAYS_INLINE_NODES: usize = 8;

pub(super) struct Callee {
    pub(super) params: Vec<Param>,
    pub(super) body: Expr,
    pub(super) nodes: usize,
}

struct RewriteEnv<'a> {
    callees: &'a BTreeMap<(String, String), Callee>,
    self_key: &'a (String, String),
    in_scrutinee: bool,
    local_lambdas: BTreeMap<String, Expr>,
}

fn is_irrefutable_pat(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::Tuple(xs) => xs.iter().all(is_irrefutable_pat),
        Pat::Record(fs) => fs.iter().all(|(_, p)| is_irrefutable_pat(p)),
        _ => false,
    }
}

pub(super) fn simplify_staged(staged: &mut [(String, String, Item)], own_names: &BTreeSet<&str>) {
    let mut counter: u32 = 0;
    for _round in 0..2 {
        let callees = collect_callees(staged, own_names);
        if callees.is_empty() {
            break;
        }
        for entry in staged.iter_mut() {
            if own_names.contains(entry.0.as_str()) {
                continue;
            }
            let cur_key = (entry.0.clone(), entry.1.clone());
            let env = RewriteEnv {
                callees: &callees,
                self_key: &cur_key,
                in_scrutinee: false,
                local_lambdas: BTreeMap::new(),
            };
            if let ItemKind::Value { body, .. } = &mut entry.2.kind
                && count_nodes(body) <= MAX_CALLER_NODES
            {
                *body = rewrite_expr(body, &env, &mut counter);
            }
        }
    }
}

fn collect_callees(
    staged: &[(String, String, Item)],
    own_names: &BTreeSet<&str>,
) -> BTreeMap<(String, String), Callee> {
    let mut map = BTreeMap::new();
    for (m, n, item) in staged {
        if own_names.contains(m.as_str()) || !n.contains("$s_") {
            continue;
        }
        let ItemKind::Value { dicts, body, .. } = &item.kind else {
            continue;
        };
        if !dicts.is_empty() {
            continue;
        }
        let ExprKind::Lambda {
            params,
            body: inner,
        } = &body.kind
        else {
            continue;
        };
        if params.is_empty()
            || !params
                .iter()
                .all(|p| p.stage == Stage::Pure && matches!(p.pat, Pat::Bind(_) | Pat::Wild))
        {
            continue;
        }
        let nodes = count_nodes(inner);
        if nodes > MAX_CALLEE_NODES || !is_renamable_expr(inner) || mentions_global(inner, m, n) {
            continue;
        }
        map.insert(
            (m.clone(), n.clone()),
            Callee {
                params: params.clone(),
                body: (**inner).clone(),
                nodes,
            },
        );
    }
    map
}

fn count_nodes(root: &Expr) -> usize {
    let mut total = 0;
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        total += 1;
        if total > MAX_CALLER_NODES {
            return total;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    total
}

fn mentions_global(root: &Expr, target_m: &str, target_n: &str) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if let ExprKind::Global { module, name, .. } = &e.kind
            && module == target_m
            && name == target_n
        {
            return true;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    false
}

fn rewrite_expr(e: &Expr, env: &RewriteEnv<'_>, counter: &mut u32) -> Expr {
    let span = e.span;
    let ty = e.ty.clone();
    let sub_env = RewriteEnv {
        callees: env.callees,
        self_key: env.self_key,
        in_scrutinee: false,
        local_lambdas: env.local_lambdas.clone(),
    };
    match &e.kind {
        ExprKind::Lambda { params, body } => {
            let mut inner_env = RewriteEnv {
                callees: env.callees,
                self_key: env.self_key,
                in_scrutinee: false,
                local_lambdas: env.local_lambdas.clone(),
            };
            let mut bs = Vec::new();
            for p in params {
                p.pat.binders(&mut bs);
            }
            for b in bs {
                inner_env.local_lambdas.remove(b);
            }
            Expr {
                kind: ExprKind::Lambda {
                    params: params.clone(),
                    body: Box::new(rewrite_expr(body, &inner_env, counter)),
                },
                span,
                ty,
            }
        }
        ExprKind::Block(stmts, tail) => rewrite_block(stmts, tail, env, (span, ty), counter),
        ExprKind::If(c, t, f) => Expr {
            kind: ExprKind::If(
                Box::new(rewrite_expr(c, &sub_env, counter)),
                Box::new(rewrite_expr(t, env, counter)),
                Box::new(rewrite_expr(f, env, counter)),
            ),
            span,
            ty,
        },
        ExprKind::Match(scrut, arms) => rewrite_match(scrut, arms, env, (span, ty), counter),
        ExprKind::Record(fields) => Expr {
            kind: ExprKind::Record(
                fields
                    .iter()
                    .map(|(l, v)| (l.clone(), rewrite_expr(v, &sub_env, counter)))
                    .collect(),
            ),
            span,
            ty,
        },
        ExprKind::Tuple(items) => Expr {
            kind: ExprKind::Tuple(
                items
                    .iter()
                    .map(|v| rewrite_expr(v, &sub_env, counter))
                    .collect(),
            ),
            span,
            ty,
        },
        ExprKind::List(items) => Expr {
            kind: ExprKind::List(
                items
                    .iter()
                    .map(|v| rewrite_expr(v, &sub_env, counter))
                    .collect(),
            ),
            span,
            ty,
        },
        ExprKind::Field(r, lbl) => Expr {
            kind: ExprKind::Field(Box::new(rewrite_expr(r, &sub_env, counter)), lbl.clone()),
            span,
            ty,
        },
        ExprKind::App { .. } => rewrite_app(e, env, counter),
        _ => e.clone(),
    }
}

fn rewrite_match(
    scrut: &Expr,
    arms: &[Arm],
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    counter: &mut u32,
) -> Expr {
    let scrut_env = RewriteEnv {
        callees: env.callees,
        self_key: env.self_key,
        in_scrutinee: true,
        local_lambdas: env.local_lambdas.clone(),
    };
    let new_scrut = rewrite_expr(scrut, &scrut_env, counter);
    let new_arms: Vec<Arm> = arms
        .iter()
        .map(|a| {
            let mut arm_body_env = RewriteEnv {
                callees: env.callees,
                self_key: env.self_key,
                in_scrutinee: env.in_scrutinee,
                local_lambdas: env.local_lambdas.clone(),
            };
            let mut arm_guard_env = RewriteEnv {
                callees: env.callees,
                self_key: env.self_key,
                in_scrutinee: false,
                local_lambdas: env.local_lambdas.clone(),
            };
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
                    .map(|g| rewrite_expr(g, &arm_guard_env, counter)),
                body: rewrite_expr(&a.body, &arm_body_env, counter),
            }
        })
        .collect();
    simplify_match(new_scrut, new_arms, span, ty, counter)
}

fn rewrite_block(
    stmts: &[Stmt],
    tail: &Expr,
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    counter: &mut u32,
) -> Expr {
    let mut cur_lambdas = env.local_lambdas.clone();
    let mut out_stmts = Vec::with_capacity(stmts.len());
    for s in stmts {
        let sub_env = RewriteEnv {
            callees: env.callees,
            self_key: env.self_key,
            in_scrutinee: false,
            local_lambdas: cur_lambdas.clone(),
        };
        match s {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let rw_val = rewrite_expr(value, &sub_env, counter);
                let mut bs = Vec::new();
                pat.binders(&mut bs);
                for b in bs {
                    cur_lambdas.remove(b);
                }
                if let Pat::Bind(name) = pat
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
                let rw_val = rewrite_expr(value, &sub_env, counter);
                cur_lambdas.remove(name);
                out_stmts.push(Stmt::Var {
                    name: name.clone(),
                    ty: vt.clone(),
                    value: rw_val,
                });
            }
            Stmt::Assign(name, value) => out_stmts.push(Stmt::Assign(
                name.clone(),
                rewrite_expr(value, &sub_env, counter),
            )),
            Stmt::Expr(v) => out_stmts.push(Stmt::Expr(rewrite_expr(v, &sub_env, counter))),
            Stmt::Fun { name, .. } => {
                cur_lambdas.remove(name);
                out_stmts.push(s.clone());
            }
        }
    }
    let tail_env = RewriteEnv {
        callees: env.callees,
        self_key: env.self_key,
        in_scrutinee: env.in_scrutinee,
        local_lambdas: cur_lambdas,
    };
    let new_tail = rewrite_expr(tail, &tail_env, counter);
    make_clean_block(out_stmts, new_tail, span, ty)
}

fn rewrite_app(e: &Expr, env: &RewriteEnv<'_>, counter: &mut u32) -> Expr {
    let sub_env = RewriteEnv {
        callees: env.callees,
        self_key: env.self_key,
        in_scrutinee: false,
        local_lambdas: env.local_lambdas.clone(),
    };
    let mut cur = e;
    let mut piped_first: Option<Expr> = None;
    if let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: true,
    } = &e.kind
    {
        piped_first = Some(rewrite_expr(arg, &sub_env, counter));
        cur = func;
    }
    let (head, raw_args) = cur.spine();
    if raw_args.iter().all(|(_, s)| *s == Stage::Pure) {
        let rw_head = rewrite_expr(head, &sub_env, counter);
        let rw_args: Vec<Expr> = raw_args
            .iter()
            .map(|(a, _)| rewrite_expr(a, &sub_env, counter))
            .collect();
        if let Some(inlined) = try_inline_or_beta(
            &rw_head,
            &rw_args,
            piped_first.as_ref(),
            env,
            (e.span, e.ty.clone()),
            counter,
        ) {
            let empty = BTreeMap::new();
            let local_env = RewriteEnv {
                callees: &empty,
                self_key: env.self_key,
                in_scrutinee: env.in_scrutinee,
                local_lambdas: env.local_lambdas.clone(),
            };
            return rewrite_expr(&inlined, &local_env, counter);
        }
        return rebuild_pure_app(rw_head, rw_args, piped_first, e.span, e.ty.clone());
    }
    let ExprKind::App {
        func,
        arg,
        stage,
        arg_first,
    } = &e.kind
    else {
        unreachable!()
    };
    Expr {
        kind: ExprKind::App {
            func: Box::new(rewrite_expr(func, &sub_env, counter)),
            arg: Box::new(rewrite_expr(arg, &sub_env, counter)),
            stage: *stage,
            arg_first: *arg_first,
        },
        span: e.span,
        ty: e.ty.clone(),
    }
}

fn try_inline_or_beta(
    head: &Expr,
    args: &[Expr],
    piped: Option<&Expr>,
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    counter: &mut u32,
) -> Option<Expr> {
    let total = args.len() + usize::from(piped.is_some());
    let resolved_head = match &head.kind {
        ExprKind::Local(n) => env.local_lambdas.get(n).unwrap_or(head),
        _ => head,
    };
    if let ExprKind::Lambda { params, body } = &resolved_head.kind
        && params.len() == total
        && params
            .iter()
            .all(|p| p.stage == Stage::Pure && is_irrefutable_pat(&p.pat))
    {
        return Some(alpha_instantiate(
            params, body, args, piped, span, ty, counter,
        ));
    }
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module == &env.self_key.0 && name == &env.self_key.1 {
        return None;
    }
    let callee = env.callees.get(&(module.clone(), name.clone()))?;
    if callee.params.len() != total {
        return None;
    }
    let has_lambda_arg = args
        .iter()
        .any(|a| matches!(a.kind, ExprKind::Lambda { .. }))
        || piped.is_some_and(|p| matches!(p.kind, ExprKind::Lambda { .. }));
    if callee.nodes > ALWAYS_INLINE_NODES && !has_lambda_arg && !env.in_scrutinee {
        return None;
    }
    Some(alpha_instantiate(
        &callee.params,
        &callee.body,
        args,
        piped,
        span,
        ty,
        counter,
    ))
}

fn rebuild_pure_app(
    head: Expr,
    args: Vec<Expr>,
    piped: Option<Expr>,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    let total = args.len() + usize::from(piped.is_some());
    let mut cur = head;
    let mut idx = 0;
    for arg in args {
        idx += 1;
        cur = Expr {
            kind: ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            ty: (idx == total).then(|| ty.clone()).flatten(),
        };
    }
    if let Some(p) = piped {
        cur = Expr {
            kind: ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(p),
                stage: Stage::Pure,
                arg_first: true,
            },
            span,
            ty,
        };
    }
    cur
}
