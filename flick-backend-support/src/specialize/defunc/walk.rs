//! Scope-aware [`SpecExpr`] walkers and type utilities for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{IrType, Stage, TypeRef};

use crate::specialize::{
    SpecArm, SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, SymbolId, ValueRep,
};

#[derive(Debug, Clone, Default)]
pub(super) struct LocalEnv {
    pub(super) locals: BTreeMap<String, (Option<TypeRef>, ValueRep)>,
}

impl LocalEnv {
    pub(super) fn insert(&mut self, name: String, ty: Option<TypeRef>, rep: ValueRep) {
        self.locals.insert(name, (ty, rep));
    }

    pub(super) fn get(&self, name: &str) -> Option<&(Option<TypeRef>, ValueRep)> {
        self.locals.get(name)
    }
}

pub(super) fn unwrap_app(expr: &SpecExpr) -> (&SpecExpr, Vec<&SpecExpr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let SpecExprKind::App { func, arg, .. } = &head.kind {
        args.push(arg.as_ref());
        head = func.as_ref();
    }
    args.reverse();
    (head, args)
}

pub(super) fn split_fun_ty(ty: &TypeRef, count: usize) -> (Vec<TypeRef>, Option<TypeRef>) {
    let mut params = Vec::with_capacity(count);
    let mut cur = ty.clone();
    for _ in 0..count {
        if let IrType::Fun { param, result, .. } = &*cur {
            params.push(param.clone());
            cur = result.clone();
        } else {
            return (params, None);
        }
    }
    (params, Some(cur))
}

pub(super) fn build_fun_ty(params: &[TypeRef], ret: TypeRef) -> TypeRef {
    params.iter().rev().fold(ret, |acc, p| {
        TypeRef::new(IrType::Fun {
            param: p.clone(),
            stage: Stage::Pure,
            result: acc,
        })
    })
}

pub(super) fn fun_arity(ty: &TypeRef) -> usize {
    let mut n = 0;
    let mut cur = ty;
    while let IrType::Fun { result, .. } = &**cur {
        n += 1;
        cur = result;
    }
    n
}

pub(super) fn rep_type(rep: &ValueRep) -> Option<TypeRef> {
    match rep {
        ValueRep::Unboxed(t) => Some(t.clone()),
        ValueRep::Boxed => None,
    }
}

pub(super) fn stmt_val(stmt: &SpecStmt) -> &SpecExpr {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => value,
    }
}

pub(super) fn collect_param_env(
    params: &[SpecParam],
    def_ty: Option<&TypeRef>,
    env: &mut LocalEnv,
) {
    let fun_tys = def_ty.map_or_else(Vec::new, |t| split_fun_ty(t, params.len()).0);
    for (idx, p) in params.iter().enumerate() {
        for (b, rep) in &p.binder_reps {
            let ty = if p.binder_reps.len() == 1 {
                rep_type(rep).or_else(|| fun_tys.get(idx).cloned())
            } else {
                rep_type(rep)
            };
            env.insert(b.clone(), ty, rep.clone());
        }
        if p.binder_reps.is_empty()
            && let SpecPat::Bind(name) = &p.pat
        {
            let ty = rep_type(&p.rep).or_else(|| fun_tys.get(idx).cloned());
            env.insert(name.clone(), ty, p.rep.clone());
        }
    }
}

pub(super) fn collect_pat_binders(pat: &SpecPat, out: &mut BTreeSet<String>) {
    match pat {
        SpecPat::Wild | SpecPat::Lit(_) => {}
        SpecPat::Bind(n) => {
            out.insert(n.clone());
        }
        SpecPat::Tuple(ps) | SpecPat::Con { args: ps, .. } => {
            for p in ps {
                collect_pat_binders(p, out);
            }
        }
        SpecPat::List(ps, rest) => {
            for p in ps {
                collect_pat_binders(p, out);
            }
            if let Some(r) = rest {
                collect_pat_binders(r, out);
            }
        }
        SpecPat::Record { fields, .. } => {
            for (_, _, p) in fields {
                collect_pat_binders(p, out);
            }
        }
        SpecPat::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pat_binders(first, out);
            }
        }
        SpecPat::As(inner, n) => {
            out.insert(n.clone());
            collect_pat_binders(inner, out);
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind structural child visitor"
)]
pub(super) fn for_each_child<'a>(expr: &'a SpecExpr, f: &mut impl FnMut(&'a SpecExpr)) {
    match &expr.kind {
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r)
        | SpecExprKind::Loop {
            condition: l,
            body: r,
        } => {
            f(l);
            f(r);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Lambda { body: e, .. } => f(e),
        SpecExprKind::If(c, t, e) => {
            f(c);
            f(t);
            f(e);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                f(stmt_val(s));
            }
            f(tail);
        }
        SpecExprKind::Match(s, arms) => {
            f(s);
            for a in arms {
                if let Some(g) = &a.guard {
                    f(g);
                }
                f(&a.body);
            }
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        }
        | SpecExprKind::Generate {
            limit: condition,
            body,
            ..
        } => {
            if let Some(c) = condition {
                f(c);
            }
            f(body);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                f(s);
            }
            f(source);
            f(body);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => f(v),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                f(e);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            f(record);
            for (_, _, _, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            f(record);
            for (_, e) in fields {
                f(e);
            }
        }
        SpecExprKind::Handle(h) => {
            f(&h.body);
            if let Some(r) = &h.ret {
                f(r);
            }
            for ef in &h.effects {
                for op in &ef.operations {
                    f(&op.function);
                }
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    f(g);
                }
                f(&arm.body);
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive mutable SpecExprKind visitor respecting lexical shadowing"
)]
pub(super) fn visit_children_mut_unshadowed(
    expr: &mut SpecExpr,
    shadow: Option<&str>,
    f: &mut impl FnMut(&mut SpecExpr),
) {
    match &mut expr.kind {
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r)
        | SpecExprKind::Loop {
            condition: l,
            body: r,
        } => {
            f(l);
            f(r);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => f(e),
        SpecExprKind::If(c, t, e) => {
            f(c);
            f(t);
            f(e);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        f(value);
                        if let Some(sn) = shadow {
                            let mut b = BTreeSet::new();
                            collect_pat_binders(pat, &mut b);
                            if b.contains(sn) {
                                return;
                            }
                        }
                    }
                    SpecStmt::Var { name, value, .. } => {
                        f(value);
                        if shadow == Some(name.as_str()) {
                            return;
                        }
                    }
                    SpecStmt::Fun {
                        name, rec, value, ..
                    } => {
                        if *rec && shadow == Some(name.as_str()) {
                            return;
                        }
                        f(value);
                        if shadow == Some(name.as_str()) {
                            return;
                        }
                    }
                    SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => f(value),
                }
            }
            f(tail);
        }
        SpecExprKind::Match(s, arms) => {
            f(s);
            for a in arms {
                if let Some(sn) = shadow {
                    let mut b = BTreeSet::new();
                    collect_pat_binders(&a.pat, &mut b);
                    if b.contains(sn) {
                        continue;
                    }
                }
                if let Some(g) = &mut a.guard {
                    f(g);
                }
                f(&mut a.body);
            }
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        }
        | SpecExprKind::Generate {
            limit: condition,
            body,
            ..
        } => {
            if let Some(c) = condition {
                f(c);
            }
            f(body);
        }
        SpecExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                f(s);
            }
            f(source);
            if let Some(sn) = shadow {
                let mut b = BTreeSet::new();
                collect_pat_binders(pat, &mut b);
                if b.contains(sn) {
                    return;
                }
            }
            f(body);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => f(v),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                f(e);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            f(record);
            for (_, _, _, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            f(record);
            for (_, e) in fields {
                f(e);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_free_locals(
    expr: &SpecExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::Local(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = bound.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        collect_free_locals(value, &inner, out);
                        collect_pat_binders(pat, &mut inner);
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        collect_free_locals(value, &inner, out);
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => {
                        collect_free_locals(value, &inner, out);
                    }
                }
            }
            collect_free_locals(tail, &inner, out);
        }
        SpecExprKind::Match(s, arms) => {
            collect_free_locals(s, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                collect_pat_binders(&arm.pat, &mut inner);
                if let Some(g) = &arm.guard {
                    collect_free_locals(g, &inner, out);
                }
                collect_free_locals(&arm.body, &inner, out);
            }
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                collect_pat_binders(&p.pat, &mut inner);
            }
            collect_free_locals(body, &inner, out);
        }
        SpecExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                collect_free_locals(s, bound, out);
            }
            collect_free_locals(source, bound, out);
            let mut inner = bound.clone();
            collect_pat_binders(pat, &mut inner);
            collect_free_locals(body, &inner, out);
        }
        _ => for_each_child(expr, &mut |child| collect_free_locals(child, bound, out)),
    }
}

pub(super) fn expr_mentions_local(expr: &SpecExpr, name: &str) -> bool {
    let mut free = BTreeSet::new();
    collect_free_locals(expr, &BTreeSet::new(), &mut free);
    free.contains(name)
}

pub(super) fn expr_mentions_outer_var(expr: &SpecExpr, local_vars: &BTreeSet<String>) -> bool {
    match &expr.kind {
        SpecExprKind::Var(n) => !local_vars.contains(n),
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = local_vars.clone();
            for s in stmts {
                match s {
                    SpecStmt::Var { name, value, .. } => {
                        if expr_mentions_outer_var(value, &inner) {
                            return true;
                        }
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(t, value) => {
                        if !inner.contains(t) || expr_mentions_outer_var(value, &inner) {
                            return true;
                        }
                    }
                    _ => {
                        if expr_mentions_outer_var(stmt_val(s), &inner) {
                            return true;
                        }
                    }
                }
            }
            expr_mentions_outer_var(tail, &inner)
        }
        _ => {
            let mut found = false;
            for_each_child(expr, &mut |child| {
                if !found && expr_mentions_outer_var(child, local_vars) {
                    found = true;
                }
            });
            found
        }
    }
}

pub(super) fn scan_def_effects(
    expr: &SpecExpr,
    has_eff: &mut bool,
    edges: &mut BTreeSet<SymbolId>,
) {
    match &expr.kind {
        SpecExprKind::Perform { .. }
        | SpecExprKind::Handle(_)
        | SpecExprKind::Await(_)
        | SpecExprKind::Task(_)
        | SpecExprKind::Yield(_)
        | SpecExprKind::Generate { .. }
        | SpecExprKind::Within(..)
        | SpecExprKind::WithOwnerEvidence(..)
        | SpecExprKind::CallFallback { .. }
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::Dicts(..)
        | SpecExprKind::Abstract(..) => *has_eff = true,
        SpecExprKind::CallDirect { target, dicts } => {
            if !dicts.is_empty() {
                *has_eff = true;
            }
            edges.insert(target.clone());
        }
        _ => {}
    }
    for_each_child(expr, &mut |child| scan_def_effects(child, has_eff, edges));
}

pub(super) fn rename_locals_in_expr(expr: &mut SpecExpr, map: &BTreeMap<String, String>) {
    if map.is_empty() {
        return;
    }
    match &mut expr.kind {
        SpecExprKind::Local(n) => {
            if let Some(new_n) = map.get(n) {
                *n = new_n.clone();
            }
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = map.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        rename_locals_in_expr(value, &inner);
                        let mut b = BTreeSet::new();
                        collect_pat_binders(pat, &mut b);
                        for k in b {
                            inner.remove(&k);
                        }
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        rename_locals_in_expr(value, &inner);
                        inner.remove(name);
                    }
                    SpecStmt::Assign(_, v) | SpecStmt::Expr(v) => rename_locals_in_expr(v, &inner),
                }
            }
            rename_locals_in_expr(tail, &inner);
        }
        SpecExprKind::Match(s, arms) => {
            rename_locals_in_expr(s, map);
            for arm in arms {
                rename_arm(arm, map);
            }
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = map.clone();
            for p in params {
                let mut b = BTreeSet::new();
                collect_pat_binders(&p.pat, &mut b);
                for k in b {
                    inner.remove(&k);
                }
            }
            rename_locals_in_expr(body, &inner);
        }
        _ => visit_children_mut_unshadowed(expr, None, &mut |child| {
            rename_locals_in_expr(child, map);
        }),
    }
}

fn rename_arm(arm: &mut SpecArm, map: &BTreeMap<String, String>) {
    let mut inner = map.clone();
    let mut b = BTreeSet::new();
    collect_pat_binders(&arm.pat, &mut b);
    for k in b {
        inner.remove(&k);
    }
    if let Some(g) = &mut arm.guard {
        rename_locals_in_expr(g, &inner);
    }
    rename_locals_in_expr(&mut arm.body, &inner);
}
