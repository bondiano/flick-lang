//! Free-variable analysis and capture substitution for materialized closures.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;

use flick_ir::{Dict, Expr, ExprKind, Lit, Pat, Span, Stmt};

use super::closure::CaptureTarget;
use crate::opt::eval::value::{each_expr_pat, walk_pat};
use crate::opt::walk::rename_dictionaries;

#[derive(Default)]
pub(super) struct LocalUse {
    pub(super) whole: bool,
    pub(super) fields: Vec<String>,
}

impl LocalUse {
    fn add_field(&mut self, label: &str) {
        if !self.fields.iter().any(|l| l == label) {
            self.fields.push(label.to_owned());
        }
    }
}

pub(super) struct FreeUses {
    pub(super) dicts: Vec<String>,
    pub(super) locals: BTreeMap<String, LocalUse>,
    pub(super) has_free_var: bool,
}

pub(super) fn collect_internal_binders(root: &Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::ControlLoop { id, .. } => {
                out.insert(id.clone());
            }
            ExprKind::Lambda { params, .. } => {
                for p in params {
                    walk_pat(&p.pat, &mut |pat| {
                        if let Pat::Bind(n) = pat {
                            out.insert(n.clone());
                        }
                    });
                }
            }
            ExprKind::Block(stmts, _) => {
                for s in stmts {
                    match s {
                        Stmt::Let { pat, .. } => walk_pat(pat, &mut |p| {
                            if let Pat::Bind(n) = p {
                                out.insert(n.clone());
                            }
                        }),
                        Stmt::Var { name, .. } | Stmt::Fun { name, .. } => {
                            out.insert(name.clone());
                        }
                        Stmt::Assign(..) | Stmt::Expr(_) => {}
                    }
                }
            }
            _ => {}
        }
        each_expr_pat(e, false, &mut |pat| {
            walk_pat(pat, &mut |p| {
                if let Pat::Bind(n) = p {
                    out.insert(n.clone());
                }
            });
        });
        e.each_child(&mut |c| stack.push(c));
    }
    out
}

pub(super) fn scan_free_uses(root: &Expr, internal: &HashSet<String>) -> FreeUses {
    enum Task<'a> {
        Expr(&'a Expr),
        PushDicts(&'a [String]),
        PopDicts(usize),
    }

    let mut free_dicts: Vec<String> = Vec::new();
    let mut locals: BTreeMap<String, LocalUse> = BTreeMap::new();
    let mut has_free_var = false;
    let mut bound_dicts: Vec<&str> = Vec::new();
    let mut stack = vec![Task::Expr(root)];
    while let Some(task) = stack.pop() {
        let e = match task {
            Task::PushDicts(dicts) => {
                bound_dicts.extend(dicts.iter().map(String::as_str));
                continue;
            }
            Task::PopDicts(count) => {
                bound_dicts.truncate(bound_dicts.len().saturating_sub(count));
                continue;
            }
            Task::Expr(e) => e,
        };
        match &e.kind {
            ExprKind::Abstract(dicts, inner) => {
                stack.push(Task::PopDicts(dicts.len()));
                stack.push(Task::Expr(inner));
                stack.push(Task::PushDicts(dicts));
                continue;
            }
            ExprKind::Dicts(_, dicts) => {
                for d in dicts {
                    scan_dict_uses(d, internal, &mut bound_dicts, &mut free_dicts, &mut locals);
                }
            }
            ExprKind::Method { dict, .. } => {
                scan_dict_uses(
                    dict,
                    internal,
                    &mut bound_dicts,
                    &mut free_dicts,
                    &mut locals,
                );
            }
            ExprKind::Block(stmts, result) => {
                stack.push(Task::Expr(result));
                for s in stmts.iter().rev() {
                    match s {
                        Stmt::Assign(name, value) => {
                            if !internal.contains(name) {
                                has_free_var = true;
                            }
                            stack.push(Task::Expr(value));
                        }
                        Stmt::Fun { dicts, value, .. } if !dicts.is_empty() => {
                            stack.push(Task::PopDicts(dicts.len()));
                            stack.push(Task::Expr(value));
                            stack.push(Task::PushDicts(dicts));
                        }
                        Stmt::Let { value, .. }
                        | Stmt::Var { value, .. }
                        | Stmt::Expr(value)
                        | Stmt::Fun { value, .. } => {
                            stack.push(Task::Expr(value));
                        }
                    }
                }
                continue;
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Field(rec, rf) if matches!(&rec.kind, ExprKind::Local(n) if !internal.contains(n)) =>
            {
                if let ExprKind::Local(n) = &rec.kind {
                    locals.entry(n.clone()).or_default().add_field(&rf.label);
                }
                continue;
            }
            ExprKind::Var(n) if !internal.contains(n) => {
                has_free_var = true;
            }
            ExprKind::Local(n) | ExprKind::Within(n, _) if !internal.contains(n) => {
                locals.entry(n.clone()).or_default().whole = true;
            }
            _ => {}
        }
        e.each_child(&mut |c| stack.push(Task::Expr(c)));
    }
    FreeUses {
        dicts: free_dicts,
        locals,
        has_free_var,
    }
}

fn scan_dict_uses<'a>(
    root: &'a Dict,
    internal: &HashSet<String>,
    bound_dicts: &mut Vec<&'a str>,
    free_dicts: &mut Vec<String>,
    locals: &mut BTreeMap<String, LocalUse>,
) {
    enum Task<'a> {
        Dict(&'a Dict),
        PushDicts(&'a [String]),
        PopDicts(usize),
    }

    let mut stack = vec![Task::Dict(root)];
    while let Some(task) = stack.pop() {
        let d = match task {
            Task::PushDicts(params) => {
                bound_dicts.extend(params.iter().map(String::as_str));
                continue;
            }
            Task::PopDicts(count) => {
                bound_dicts.truncate(bound_dicts.len().saturating_sub(count));
                continue;
            }
            Task::Dict(d) => d,
        };
        match d {
            Dict::Given(name) => {
                if !bound_dicts.iter().any(|b| b == name) && !free_dicts.iter().any(|x| x == name) {
                    free_dicts.push(name.clone());
                }
            }
            Dict::Field(local) | Dict::Opened { binder: local, .. } => {
                if !internal.contains(local) {
                    locals.entry(local.clone()).or_default().whole = true;
                }
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                for a in args {
                    stack.push(Task::Dict(a));
                }
            }
            Dict::Super { dict, .. } => stack.push(Task::Dict(dict)),
            Dict::Apply { func, args } => {
                stack.push(Task::Dict(func));
                for a in args {
                    stack.push(Task::Dict(a));
                }
            }
            Dict::Lambda { params, body } => {
                stack.push(Task::PopDicts(params.len()));
                stack.push(Task::Dict(body));
                stack.push(Task::PushDicts(params));
            }
            Dict::Value { .. } | Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => {}
        }
    }
}

fn is_simple_atom(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(Lit::String(s)) => s.len() <= 32,
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Global { .. } | ExprKind::Con(_) => true,
        ExprKind::Neg(_, inner) => matches!(inner.kind, ExprKind::Lit(_)),
        _ => false,
    }
}

#[inline(never)]
pub(super) fn finish_closure(
    mut lambda: Expr,
    span: Span,
    done: Vec<(CaptureTarget, Expr)>,
    preserve_types: bool,
) -> Expr {
    let ExprKind::Lambda { body, .. } = &mut lambda.kind else {
        return lambda;
    };
    let mut stmts = Vec::new();
    for (target, cap_expr) in done {
        match target {
            CaptureTarget::Whole { local, cap_name } => {
                if is_simple_atom(&cap_expr) {
                    subst_free_local(body, &local, &cap_expr);
                    if let ExprKind::Local(alias) = &cap_expr.kind {
                        let map = HashMap::from([(local, alias.clone())]);
                        rename_dictionaries_rec(body, &map);
                    }
                } else {
                    let cap_ty = preserve_types.then(|| cap_expr.ty.clone()).flatten();
                    let replacement =
                        Expr::with_ty(ExprKind::Local(cap_name.clone()), span, cap_ty.clone());
                    subst_free_local(body, &local, &replacement);
                    let map = HashMap::from([(local, cap_name.clone())]);
                    rename_dictionaries_rec(body, &map);
                    let bt = cap_ty.map_or_default(|t| vec![(cap_name.clone(), t)]);
                    stmts.push(Stmt::let_typed(Pat::Bind(cap_name), bt, cap_expr));
                }
            }
            CaptureTarget::Field {
                local,
                label,
                cap_name,
            } => {
                if is_simple_atom(&cap_expr) {
                    subst_free_field(body, &local, &label, &cap_expr);
                } else {
                    let cap_ty = preserve_types.then(|| cap_expr.ty.clone()).flatten();
                    let replacement =
                        Expr::with_ty(ExprKind::Local(cap_name.clone()), span, cap_ty.clone());
                    subst_free_field(body, &local, &label, &replacement);
                    let bt = cap_ty.map_or_default(|t| vec![(cap_name.clone(), t)]);
                    stmts.push(Stmt::let_typed(Pat::Bind(cap_name), bt, cap_expr));
                }
            }
        }
    }
    if !stmts.is_empty() {
        let inner = mem::replace(&mut **body, Expr::new(ExprKind::Lit(Lit::Unit), span));
        let body_ty = preserve_types.then(|| inner.ty.clone()).flatten();
        **body = Expr::with_ty(ExprKind::Block(stmts, Box::new(inner)), span, body_ty);
    }
    lambda
}

fn subst_free_local(e: &mut Expr, local: &str, replacement: &Expr) {
    if matches!(&e.kind, ExprKind::Local(n) if n == local) {
        let old_ty = e.ty.clone();
        *e = replacement.clone();
        if e.ty.is_none() {
            e.ty = old_ty;
        }
        return;
    }
    e.each_child_mut(&mut |c| subst_free_local(c, local, replacement));
}

fn subst_free_field(e: &mut Expr, local: &str, label: &str, replacement: &Expr) {
    if let ExprKind::Field(rec, rf) = &e.kind
        && rf.label == label
        && matches!(&rec.kind, ExprKind::Local(n) if n == local)
    {
        let old_ty = e.ty.clone();
        *e = replacement.clone();
        if e.ty.is_none() {
            e.ty = old_ty;
        }
        return;
    }
    e.each_child_mut(&mut |c| subst_free_field(c, local, label, replacement));
}

fn rename_dictionaries_rec(e: &mut Expr, map: &HashMap<String, String>) {
    rename_dictionaries(e, map);
    e.each_child_mut(&mut |c| rename_dictionaries_rec(c, map));
}
