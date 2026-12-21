//! Alpha-instantiation, dead pure binding cleanup, and `Match` fusion helpers
//! for [`super::post_opt`].

use std::collections::BTreeMap;

use flick_ir::{Arm, Constructor, Expr, ExprKind, Param, Pat, Span, Stage, Stmt, TypeRef};

pub(super) fn is_pure_inert(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Lambda { .. } => true,
        ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().all(is_pure_inert),
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| is_pure_inert(v)),
        ExprKind::Field(r, _) => is_pure_inert(r),
        _ => {
            let (head, args) = e.spine();
            matches!(&head.kind, ExprKind::Con(c) if args.len() <= c.arity)
                && args
                    .iter()
                    .all(|(a, s)| *s == Stage::Pure && is_pure_inert(a))
        }
    }
}

pub(super) fn alpha_instantiate(
    params: &[Param],
    body: &Expr,
    args: &[Expr],
    piped: Option<&Expr>,
    span: Span,
    ty: Option<TypeRef>,
    counter: &mut u32,
) -> Expr {
    *counter += 1;
    let tag = *counter;
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    let mut stmts = Vec::with_capacity(params.len());

    if let Some(piped_val) = piped
        && let Some(last_param) = params.last()
    {
        let pat = rename_pat(&last_param.pat, tag, &mut env);
        let bts = rename_binder_types(&last_param.binder_types, &env);
        stmts.push(Stmt::Let {
            pat,
            binder_types: bts,
            value: piped_val.clone(),
        });
        for (param, arg) in params[..params.len() - 1].iter().zip(args) {
            let pat = rename_pat(&param.pat, tag, &mut env);
            let bts = rename_binder_types(&param.binder_types, &env);
            stmts.push(Stmt::Let {
                pat,
                binder_types: bts,
                value: arg.clone(),
            });
        }
    } else {
        for (param, arg) in params.iter().zip(args) {
            let pat = rename_pat(&param.pat, tag, &mut env);
            let bts = rename_binder_types(&param.binder_types, &env);
            stmts.push(Stmt::Let {
                pat,
                binder_types: bts,
                value: arg.clone(),
            });
        }
    }

    let mut inst_body = rename_expr(body, tag, &mut env);
    if ty.is_some() {
        inst_body.ty.clone_from(&ty);
    }
    make_clean_block(stmts, inst_body, span, ty)
}

pub(super) fn make_clean_block(
    stmts: Vec<Stmt>,
    tail: Expr,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    let mut flat = Vec::with_capacity(stmts.len());
    for s in stmts {
        flatten_stmt(s, &mut flat);
    }
    let final_tail = match tail.into_parts() {
        (ExprKind::Block(inner, inner_tail), _, _) => {
            for s in inner {
                flatten_stmt(s, &mut flat);
            }
            *inner_tail
        }
        (other, tail_span, tail_ty) => Expr {
            kind: other,
            span: tail_span,
            ty: ty.clone().or(tail_ty),
        },
    };
    let mut aliases: BTreeMap<String, Expr> = BTreeMap::new();
    let mut kept = Vec::with_capacity(flat.len());
    for i in 0..flat.len() {
        let cur = if aliases.is_empty() {
            flat[i].clone()
        } else {
            subst_box_aliases_stmt(&flat[i], &aliases)
        };
        match &cur {
            Stmt::Let {
                pat: Pat::Wild,
                value,
                ..
            } if is_pure_inert(value) => {}
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } if name.starts_with("$box_")
                && name.contains("$si")
                && matches!(value.kind, ExprKind::Local(_)) =>
            {
                aliases.insert(name.clone(), value.clone());
            }
            Stmt::Let {
                pat: Pat::Bind(name),
                value,
                ..
            } if is_pure_inert(value) && !stmts_or_tail_use(name, &flat[i + 1..], &final_tail) => {}
            _ => kept.push(cur),
        }
    }
    let final_tail = if aliases.is_empty() {
        final_tail
    } else {
        subst_box_aliases_expr(&final_tail, &aliases)
    };
    if kept.is_empty() {
        let mut res = final_tail;
        if ty.is_some() {
            res.ty = ty;
        }
        res
    } else {
        Expr {
            kind: ExprKind::Block(kept, Box::new(final_tail)),
            span,
            ty,
        }
    }
}

fn flatten_stmt(stmt: Stmt, out: &mut Vec<Stmt>) {
    if let Stmt::Let {
        pat,
        binder_types,
        value,
    } = stmt
    {
        if matches!(value.kind, ExprKind::Block(..)) {
            let ExprKind::Block(inner_stmts, inner_tail) = value.into_kind() else {
                unreachable!()
            };
            for s in inner_stmts {
                flatten_stmt(s, out);
            }
            out.push(Stmt::Let {
                pat,
                binder_types,
                value: *inner_tail,
            });
        } else {
            out.push(Stmt::Let {
                pat,
                binder_types,
                value,
            });
        }
    } else {
        out.push(stmt);
    }
}

fn stmts_or_tail_use(name: &str, rest: &[Stmt], tail: &Expr) -> bool {
    stmts_use_count(name, rest, tail) > 0
}

fn stmts_use_count(name: &str, rest: &[Stmt], tail: &Expr) -> usize {
    let mut n = tail.uses(name);
    for s in rest {
        match s {
            Stmt::Let { value, .. }
            | Stmt::Var { value, .. }
            | Stmt::Expr(value)
            | Stmt::Fun { value, .. } => n += value.uses(name),
            Stmt::Assign(lhs, value) => {
                if lhs == name {
                    n += 1;
                }
                n += value.uses(name);
            }
        }
    }
    n
}

pub(super) fn simplify_match(
    scrut: Expr,
    arms: Vec<Arm>,
    span: Span,
    ty: Option<TypeRef>,
    counter: &mut u32,
) -> Expr {
    if matches!(scrut.kind, ExprKind::Block(..)) {
        let ExprKind::Block(stmts, inner_tail) = scrut.into_kind() else {
            unreachable!()
        };
        let inner_match = simplify_match(*inner_tail, arms, span, ty.clone(), counter);
        return make_clean_block(stmts, inner_match, span, ty);
    }
    if arms_are_simple_con(&arms) {
        if let Some((ctor, fields)) = extract_pure_con_app(&scrut)
            && let Some(arm) = arms
                .iter()
                .find(|a| matches!(&a.pat, Pat::Con(c, ps) if same_con(c, ctor) && ps.len() == fields.len()))
        {
            let Pat::Con(_, sub_pats) = &arm.pat else {
                unreachable!()
            };
            *counter += 1;
            let tag = *counter;
            let mut env = BTreeMap::new();
            let mut stmts = Vec::with_capacity(fields.len());
            for (sp, fv) in sub_pats.iter().zip(fields) {
                let rpat = rename_pat(sp, tag, &mut env);
                let bts = rename_binder_types(&arm.binder_types, &env);
                stmts.push(Stmt::Let {
                    pat: rpat,
                    binder_types: bts,
                    value: fv,
                });
            }
            let rbody = rename_expr(&arm.body, tag, &mut env);
            return make_clean_block(stmts, rbody, span, ty);
        }
        if arms.len() <= 3
            && let ExprKind::Match(_, inner_arms) = &scrut.kind
            && inner_arms.len() <= 3
            && inner_arms
                .iter()
                .filter(|ia| extract_pure_con_app(&ia.body).is_none())
                .count()
                <= 1
        {
            let ExprKind::Match(inner_scrut, inner_arms) = scrut.into_kind() else {
                unreachable!()
            };
            let pushed: Vec<Arm> = inner_arms
                .into_iter()
                .map(|ia| Arm {
                    pat: ia.pat,
                    binder_types: ia.binder_types,
                    guard: ia.guard,
                    body: simplify_match(ia.body, arms.clone(), span, ty.clone(), counter),
                })
                .collect();
            return Expr {
                kind: ExprKind::Match(inner_scrut, pushed),
                span,
                ty,
            };
        }
    }
    Expr {
        kind: ExprKind::Match(Box::new(scrut), arms),
        span,
        ty,
    }
}

fn same_con(a: &Constructor, b: &Constructor) -> bool {
    a.module == b.module && a.name == b.name
}

fn arms_are_simple_con(arms: &[Arm]) -> bool {
    !arms.is_empty()
        && arms.iter().all(|a| {
            a.guard.is_none()
                && matches!(
                    &a.pat,
                    Pat::Con(_, subs) if subs.iter().all(|p| matches!(p, Pat::Bind(_) | Pat::Wild))
                )
        })
}

fn extract_pure_con_app(e: &Expr) -> Option<(&Constructor, Vec<Expr>)> {
    let (head, args) = e.spine();
    let ExprKind::Con(c) = &head.kind else {
        return None;
    };
    if args.len() != c.arity || args.iter().any(|(_, s)| *s != Stage::Pure) {
        return None;
    }
    Some((c, args.into_iter().map(|(a, _)| a.clone()).collect()))
}

fn rename_pat(pat: &Pat, tag: u32, env: &mut BTreeMap<String, String>) -> Pat {
    match pat {
        Pat::Wild => Pat::Wild,
        Pat::Lit(l) => Pat::Lit(l.clone()),
        Pat::Bind(name) => {
            let fresh = format!("{name}$si{tag}");
            env.insert(name.clone(), fresh.clone());
            Pat::Bind(fresh)
        }
        Pat::Tuple(xs) => Pat::Tuple(xs.iter().map(|p| rename_pat(p, tag, env)).collect()),
        Pat::List(xs, rest) => Pat::List(
            xs.iter().map(|p| rename_pat(p, tag, env)).collect(),
            rest.as_ref().map(|r| Box::new(rename_pat(r, tag, env))),
        ),
        Pat::Record(fs) => Pat::Record(
            fs.iter()
                .map(|(l, p)| (l.clone(), rename_pat(p, tag, env)))
                .collect(),
        ),
        Pat::Con(c, xs) => Pat::Con(
            c.clone(),
            xs.iter().map(|p| rename_pat(p, tag, env)).collect(),
        ),
        Pat::Or(xs) => Pat::Or(xs.iter().map(|p| rename_pat(p, tag, env)).collect()),
        Pat::As(inner, name) => {
            let inner = rename_pat(inner, tag, env);
            let fresh = format!("{name}$si{tag}");
            env.insert(name.clone(), fresh.clone());
            Pat::As(Box::new(inner), fresh)
        }
    }
}

fn rename_binder_types(
    bts: &[(String, TypeRef)],
    env: &BTreeMap<String, String>,
) -> Vec<(String, TypeRef)> {
    bts.iter()
        .map(|(n, t)| (env.get(n).cloned().unwrap_or_else(|| n.clone()), t.clone()))
        .collect()
}

pub(super) fn is_renamable_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Var(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Label(_)
        | ExprKind::ServiceTag(_) => true,
        ExprKind::Lambda { body, .. }
        | ExprKind::Field(body, _)
        | ExprKind::Not(body)
        | ExprKind::Neg(_, body)
        | ExprKind::Unwrap(body)
        | ExprKind::Ignore(body)
        | ExprKind::Dicts(body, _) => is_renamable_expr(body),
        ExprKind::If(c, t, f) => {
            is_renamable_expr(c) && is_renamable_expr(t) && is_renamable_expr(f)
        }
        ExprKind::App { func, arg, .. }
        | ExprKind::Binary(_, func, arg)
        | ExprKind::RecordOverlay(func, arg) => is_renamable_expr(func) && is_renamable_expr(arg),
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| is_renamable_expr(v)),
        ExprKind::Update(b, fs) => {
            is_renamable_expr(b) && fs.iter().all(|(_, v)| is_renamable_expr(v))
        }
        ExprKind::Tuple(xs) | ExprKind::List(xs) => xs.iter().all(is_renamable_expr),
        ExprKind::Match(scrut, arms) => {
            is_renamable_expr(scrut)
                && arms.iter().all(|a| {
                    a.guard.as_ref().is_none_or(is_renamable_expr) && is_renamable_expr(&a.body)
                })
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| match s {
                Stmt::Let { value, .. }
                | Stmt::Var { value, .. }
                | Stmt::Assign(_, value)
                | Stmt::Expr(value) => is_renamable_expr(value),
                Stmt::Fun { .. } => false,
            }) && is_renamable_expr(tail)
        }
        _ => false,
    }
}

fn rename_expr(e: &Expr, tag: u32, env: &mut BTreeMap<String, String>) -> Expr {
    let span = e.span;
    let ty = e.ty.clone();
    let kind = match &e.kind {
        ExprKind::Local(n) => ExprKind::Local(env.get(n).cloned().unwrap_or_else(|| n.clone())),
        ExprKind::Var(n) => ExprKind::Var(env.get(n).cloned().unwrap_or_else(|| n.clone())),
        ExprKind::Lambda { params, body } => {
            let mut sub = env.clone();
            let new_params = params
                .iter()
                .map(|p| {
                    let pat = rename_pat(&p.pat, tag, &mut sub);
                    let binder_types = rename_binder_types(&p.binder_types, &sub);
                    Param {
                        pat,
                        stage: p.stage,
                        ty: p.ty.clone(),
                        binder_types,
                    }
                })
                .collect();
            ExprKind::Lambda {
                params: new_params,
                body: Box::new(rename_expr(body, tag, &mut sub)),
            }
        }
        ExprKind::Block(stmts, tail) => rename_block(stmts, tail, tag, env),
        ExprKind::Match(scrut, arms) => ExprKind::Match(
            Box::new(rename_expr(scrut, tag, env)),
            arms.iter()
                .map(|a| {
                    let mut sub = env.clone();
                    let pat = rename_pat(&a.pat, tag, &mut sub);
                    let binder_types = rename_binder_types(&a.binder_types, &sub);
                    let guard = a.guard.as_ref().map(|g| rename_expr(g, tag, &mut sub));
                    let body = rename_expr(&a.body, tag, &mut sub);
                    Arm {
                        pat,
                        binder_types,
                        guard,
                        body,
                    }
                })
                .collect(),
        ),
        ExprKind::If(c, t, f) => ExprKind::If(
            Box::new(rename_expr(c, tag, env)),
            Box::new(rename_expr(t, tag, env)),
            Box::new(rename_expr(f, tag, env)),
        ),
        ExprKind::App {
            func,
            arg,
            stage,
            arg_first,
        } => ExprKind::App {
            func: Box::new(rename_expr(func, tag, env)),
            arg: Box::new(rename_expr(arg, tag, env)),
            stage: *stage,
            arg_first: *arg_first,
        },
        ExprKind::Record(fs) => ExprKind::Record(
            fs.iter()
                .map(|(l, v)| (l.clone(), rename_expr(v, tag, env)))
                .collect(),
        ),
        ExprKind::Update(b, fs) => ExprKind::Update(
            Box::new(rename_expr(b, tag, env)),
            fs.iter()
                .map(|(l, v)| (l.clone(), rename_expr(v, tag, env)))
                .collect(),
        ),
        ExprKind::RecordOverlay(l, r) => ExprKind::RecordOverlay(
            Box::new(rename_expr(l, tag, env)),
            Box::new(rename_expr(r, tag, env)),
        ),
        ExprKind::Tuple(xs) => {
            ExprKind::Tuple(xs.iter().map(|v| rename_expr(v, tag, env)).collect())
        }
        ExprKind::List(xs) => ExprKind::List(xs.iter().map(|v| rename_expr(v, tag, env)).collect()),
        ExprKind::Field(r, lbl) => ExprKind::Field(Box::new(rename_expr(r, tag, env)), lbl.clone()),
        ExprKind::Binary(op, l, r) => ExprKind::Binary(
            *op,
            Box::new(rename_expr(l, tag, env)),
            Box::new(rename_expr(r, tag, env)),
        ),
        ExprKind::Not(inner) => ExprKind::Not(Box::new(rename_expr(inner, tag, env))),
        ExprKind::Neg(num, inner) => ExprKind::Neg(*num, Box::new(rename_expr(inner, tag, env))),
        ExprKind::Unwrap(inner) => ExprKind::Unwrap(Box::new(rename_expr(inner, tag, env))),
        ExprKind::Ignore(inner) => ExprKind::Ignore(Box::new(rename_expr(inner, tag, env))),
        ExprKind::Dicts(inner, ds) => {
            ExprKind::Dicts(Box::new(rename_expr(inner, tag, env)), ds.clone())
        }
        _ => e.kind.clone(),
    };
    Expr { kind, span, ty }
}

fn rename_block(stmts: &[Stmt], tail: &Expr, tag: u32, env: &BTreeMap<String, String>) -> ExprKind {
    let mut sub = env.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let v = rename_expr(value, tag, &mut sub);
                let p = rename_pat(pat, tag, &mut sub);
                let bts = rename_binder_types(binder_types, &sub);
                out.push(Stmt::Let {
                    pat: p,
                    binder_types: bts,
                    value: v,
                });
            }
            Stmt::Var {
                name,
                ty: vt,
                value,
            } => {
                let v = rename_expr(value, tag, &mut sub);
                let fresh = format!("{name}$si{tag}");
                sub.insert(name.clone(), fresh.clone());
                out.push(Stmt::Var {
                    name: fresh,
                    ty: vt.clone(),
                    value: v,
                });
            }
            Stmt::Assign(name, value) => {
                let lhs = sub.get(name).cloned().unwrap_or_else(|| name.clone());
                out.push(Stmt::Assign(lhs, rename_expr(value, tag, &mut sub)));
            }
            Stmt::Expr(v) => out.push(Stmt::Expr(rename_expr(v, tag, &mut sub))),
            Stmt::Fun { .. } => out.push(s.clone()),
        }
    }
    ExprKind::Block(out, Box::new(rename_expr(tail, tag, &mut sub)))
}

fn subst_box_aliases_stmt(s: &Stmt, aliases: &BTreeMap<String, Expr>) -> Stmt {
    match s {
        Stmt::Let {
            pat,
            binder_types,
            value,
        } => Stmt::Let {
            pat: pat.clone(),
            binder_types: binder_types.clone(),
            value: subst_box_aliases_expr(value, aliases),
        },
        Stmt::Var { name, ty, value } => Stmt::Var {
            name: name.clone(),
            ty: ty.clone(),
            value: subst_box_aliases_expr(value, aliases),
        },
        Stmt::Assign(name, value) => {
            Stmt::Assign(name.clone(), subst_box_aliases_expr(value, aliases))
        }
        Stmt::Expr(v) => Stmt::Expr(subst_box_aliases_expr(v, aliases)),
        Stmt::Fun { .. } => s.clone(),
    }
}

fn subst_box_aliases_expr(e: &Expr, aliases: &BTreeMap<String, Expr>) -> Expr {
    if let ExprKind::Local(n) = &e.kind
        && let Some(src) = aliases.get(n)
    {
        return src.clone();
    }
    let mut copy = e.clone();
    copy.each_child_mut(&mut |c| *c = subst_box_aliases_expr(c, aliases));
    copy
}
