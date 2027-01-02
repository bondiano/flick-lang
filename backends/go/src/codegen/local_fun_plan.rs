//! Usage, tail-reference, and fiber-requirement analysis for direct Go local
//! `Stmt::Fun` bindings.

use std::collections::HashMap;
use std::slice;

use flick_backend_support::tail::{Callee, Calls, Target, in_region, jumpable, self_call};
use flick_ir::{BinOp, Expr, ExprKind, Param, Pat, Stage, Stmt};

use super::Gen;
use super::opt_builtin::OptBuiltin;

/// Summary of how a local `Stmt::Fun` binding is used in its enclosing scope.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct LocalFunUse {
    /// Referenced outside a saturated call head (returned, passed, partially applied, etc.).
    pub(super) escapes: bool,
    /// Called in saturated position at least once.
    pub(super) has_direct_call: bool,
}

/// Scans `rec_bodies`, `rest`, and `result` for references to `name` of `arity`,
/// respecting lexical shadowing.
pub(super) fn scan_local_fun_use(
    name: &str,
    arity: usize,
    rec_bodies: &[&Expr],
    rest: &[Stmt],
    result: Option<&Expr>,
) -> LocalFunUse {
    let mut out = LocalFunUse::default();
    for body in rec_bodies {
        scan_expr_use(name, arity, body, &mut out);
    }
    scan_block_use(name, arity, rest, result, &mut out);
    out
}

fn scan_block_use(
    name: &str,
    arity: usize,
    stmts: &[Stmt],
    result: Option<&Expr>,
    out: &mut LocalFunUse,
) {
    let mut i = 0;
    while i < stmts.len() {
        if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
            let mut end = i + 1;
            while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                end += 1;
            }
            if stmts[i..end]
                .iter()
                .any(|s| matches!(s, Stmt::Fun { name: n, .. } if n == name))
            {
                return;
            }
            for s in &stmts[i..end] {
                if let Stmt::Fun { value, .. } = s {
                    scan_expr_use(name, arity, value, out);
                }
            }
            i = end;
            continue;
        }
        match &stmts[i] {
            Stmt::Let { pat, value, .. } => {
                scan_expr_use(name, arity, value, out);
                if pat_binds(pat, name) {
                    return;
                }
            }
            Stmt::Var { name: n, value, .. } | Stmt::Fun { name: n, value, .. } => {
                scan_expr_use(name, arity, value, out);
                if n == name {
                    return;
                }
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => {
                scan_expr_use(name, arity, value, out);
            }
        }
        i += 1;
    }
    if let Some(res) = result {
        scan_expr_use(name, arity, res, out);
    }
}

fn scan_expr_use(name: &str, arity: usize, e: &Expr, out: &mut LocalFunUse) {
    match &e.kind {
        ExprKind::Local(n) if n == name => {
            out.escapes = true;
        }
        ExprKind::App { .. } => {
            let (head, args, piped) = unwind_app(e);
            if matches!(&head.kind, ExprKind::Local(n) if n == name) {
                let total = args.len() + usize::from(piped.is_some());
                if total >= arity {
                    out.has_direct_call = true;
                } else {
                    out.escapes = true;
                }
            } else {
                scan_expr_use(name, arity, head, out);
            }
            for (arg, _) in args {
                scan_expr_use(name, arity, arg, out);
            }
            if let Some(p) = piped {
                scan_expr_use(name, arity, p, out);
            }
        }
        ExprKind::Lambda { params, body } => {
            if !params.iter().any(|p| pat_binds(&p.pat, name)) {
                scan_expr_use(name, arity, body, out);
            }
        }
        ExprKind::Block(stmts, tail) => {
            scan_block_use(name, arity, stmts, Some(tail), out);
        }
        ExprKind::Match(scrut, arms) => {
            scan_expr_use(name, arity, scrut, out);
            for arm in arms {
                if !pat_binds(&arm.pat, name) {
                    if let Some(g) = &arm.guard {
                        scan_expr_use(name, arity, g, out);
                    }
                    scan_expr_use(name, arity, &arm.body, out);
                }
            }
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                scan_expr_use(name, arity, s, out);
            }
            scan_expr_use(name, arity, source, out);
            if !pat_binds(pat, name) {
                scan_expr_use(name, arity, body, out);
            }
        }
        _ => e.each_child(&mut |c| scan_expr_use(name, arity, c, out)),
    }
}

/// Whether `body` contains any reference to `Local(name)` that will NOT be
/// eliminated into a self-tail-call `continue` jump by `loops.rs`.
pub(super) fn has_non_tail_local_ref(
    name: &str,
    arity: usize,
    params: &[Param],
    body: &Expr,
) -> bool {
    let target = (
        Target {
            callee: Callee::Local(name.to_owned()),
            dicts: Vec::new(),
        },
        arity,
    );
    let can_jump = jumpable(params, Calls::Direct);
    expr_has_non_tail_ref(name, &target, in_region(body), can_jump)
}

fn expr_has_non_tail_ref(name: &str, target: &(Target, usize), e: &Expr, in_tail: bool) -> bool {
    if in_tail && let Some((_, args)) = self_call(e, slice::from_ref(target), Calls::Direct) {
        return args
            .iter()
            .any(|arg| expr_has_non_tail_ref(name, target, arg, false));
    }
    match &e.kind {
        ExprKind::Local(n) => n == name,
        ExprKind::Block(stmts, tail) => block_has_non_tail_ref(name, target, stmts, tail, in_tail),
        ExprKind::If(c, t, f) => {
            expr_has_non_tail_ref(name, target, c, false)
                || expr_has_non_tail_ref(name, target, t, in_tail)
                || expr_has_non_tail_ref(name, target, f, in_tail)
        }
        ExprKind::Match(scrut, arms) => {
            if expr_has_non_tail_ref(name, target, scrut, false) {
                return true;
            }
            arms.iter().any(|arm| {
                !pat_binds(&arm.pat, name)
                    && (arm
                        .guard
                        .as_ref()
                        .is_some_and(|g| expr_has_non_tail_ref(name, target, g, false))
                        || expr_has_non_tail_ref(name, target, &arm.body, in_tail))
            })
        }
        ExprKind::Binary(BinOp::And | BinOp::Or, l, r) if in_tail => {
            expr_has_non_tail_ref(name, target, l, false)
                || expr_has_non_tail_ref(name, target, r, true)
        }
        ExprKind::Lambda { params, body } => {
            !params.iter().any(|p| pat_binds(&p.pat, name))
                && expr_has_non_tail_ref(name, target, body, false)
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            stop.as_ref()
                .is_some_and(|s| expr_has_non_tail_ref(name, target, s, false))
                || expr_has_non_tail_ref(name, target, source, false)
                || (!pat_binds(pat, name) && expr_has_non_tail_ref(name, target, body, false))
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| found |= expr_has_non_tail_ref(name, target, c, false));
            found
        }
    }
}

fn block_has_non_tail_ref(
    name: &str,
    target: &(Target, usize),
    stmts: &[Stmt],
    tail: &Expr,
    in_tail: bool,
) -> bool {
    let mut i = 0;
    while i < stmts.len() {
        if matches!(stmts[i], Stmt::Fun { rec: true, .. }) {
            let mut end = i + 1;
            while end < stmts.len() && matches!(stmts[end], Stmt::Fun { rec: true, .. }) {
                end += 1;
            }
            if stmts[i..end]
                .iter()
                .any(|s| matches!(s, Stmt::Fun { name: n, .. } if n == name))
            {
                return false;
            }
            for s in &stmts[i..end] {
                if let Stmt::Fun { value, .. } = s
                    && expr_has_non_tail_ref(name, target, value, false)
                {
                    return true;
                }
            }
            i = end;
            continue;
        }
        match &stmts[i] {
            Stmt::Let { pat, value, .. } => {
                if expr_has_non_tail_ref(name, target, value, false) {
                    return true;
                }
                if pat_binds(pat, name) {
                    return false;
                }
            }
            Stmt::Var { name: n, value, .. } | Stmt::Fun { name: n, value, .. } => {
                if expr_has_non_tail_ref(name, target, value, false) {
                    return true;
                }
                if n == name {
                    return false;
                }
            }
            Stmt::Assign(_, value) | Stmt::Expr(value) => {
                if expr_has_non_tail_ref(name, target, value, false) {
                    return true;
                }
            }
        }
        i += 1;
    }
    expr_has_non_tail_ref(name, target, tail, in_tail)
}

/// Computes `takes_fiber` for each planned member of a `rec: true` run via
/// conservative fixed-point analysis: pure members whose bodies only perform
/// strictly fiber-free operations and saturated calls to fiber-free local
/// functions omit `*flickrt.Fiber`.
pub(super) fn rec_run_takes_fiber(
    g: &Gen<'_>,
    run: &[Stmt],
    plans: &[Option<(usize, u64)>],
) -> Vec<bool> {
    let mut takes_fiber: Vec<bool> = plans
        .iter()
        .map(|p| match p {
            Some((_, effects)) => *effects != 0,
            None => true,
        })
        .collect();
    let base_free: HashMap<String, usize> = g
        .local_funcs
        .iter()
        .filter(|(_, lf)| !lf.takes_fiber)
        .map(|(n, lf)| (n.clone(), lf.params))
        .collect();
    loop {
        let mut allowed = base_free.clone();
        for (stmt, (plan, &needs_fb)) in run.iter().zip(plans.iter().zip(&takes_fiber)) {
            if let Stmt::Fun { name, .. } = stmt {
                if let Some((arity, _)) = plan
                    && !needs_fb
                {
                    allowed.insert(name.clone(), *arity);
                } else {
                    allowed.remove(name);
                }
            }
        }
        let mut changed = false;
        for (i, stmt) in run.iter().enumerate() {
            if takes_fiber[i] {
                continue;
            }
            let Stmt::Fun { value, .. } = stmt else {
                continue;
            };
            let ExprKind::Lambda { params, body } = &value.kind else {
                takes_fiber[i] = true;
                changed = true;
                continue;
            };
            let mut body_allowed = allowed.clone();
            let mut bs = Vec::new();
            let mut param_or = false;
            for p in params {
                param_or |= pat_has_or(&p.pat);
                p.pat.binders(&mut bs);
            }
            for b in bs {
                body_allowed.remove(b);
            }
            if param_or || expr_may_need_fiber(g, body, &body_allowed) {
                takes_fiber[i] = true;
                changed = true;
            }
        }
        if !changed {
            return takes_fiber;
        }
    }
}

fn expr_may_need_fiber(g: &Gen<'_>, e: &Expr, allowed_free: &HashMap<String, usize>) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Var(_)
        | ExprKind::Con(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_) => false,
        ExprKind::Not(x)
        | ExprKind::Neg(_, x)
        | ExprKind::Ignore(x)
        | ExprKind::Unwrap(x)
        | ExprKind::Field(x, _) => expr_may_need_fiber(g, x, allowed_free),
        ExprKind::Binary(_, l, r) | ExprKind::RecordOverlay(l, r) => {
            expr_may_need_fiber(g, l, allowed_free) || expr_may_need_fiber(g, r, allowed_free)
        }
        ExprKind::Tuple(xs) | ExprKind::List(xs) => {
            xs.iter().any(|x| expr_may_need_fiber(g, x, allowed_free))
        }
        ExprKind::Record(fs) => fs
            .iter()
            .any(|(_, v)| expr_may_need_fiber(g, v, allowed_free)),
        ExprKind::Update(b, fs) => {
            expr_may_need_fiber(g, b, allowed_free)
                || fs
                    .iter()
                    .any(|(_, v)| expr_may_need_fiber(g, v, allowed_free))
        }
        ExprKind::If(cond, then_e, else_e) => {
            expr_may_need_fiber(g, cond, allowed_free)
                || expr_may_need_fiber(g, then_e, allowed_free)
                || expr_may_need_fiber(g, else_e, allowed_free)
        }
        ExprKind::Loop { condition, body } => {
            expr_may_need_fiber(g, condition, allowed_free)
                || expr_may_need_fiber(g, body, allowed_free)
        }
        ExprKind::Match(scrut, arms) => {
            if expr_may_need_fiber(g, scrut, allowed_free) {
                return true;
            }
            for arm in arms {
                if pat_has_or(&arm.pat) {
                    return true;
                }
                let mut sub = allowed_free.clone();
                let mut bs = Vec::new();
                arm.pat.binders(&mut bs);
                for b in bs {
                    sub.remove(b);
                }
                if arm
                    .guard
                    .as_ref()
                    .is_some_and(|guard| expr_may_need_fiber(g, guard, &sub))
                    || expr_may_need_fiber(g, &arm.body, &sub)
                {
                    return true;
                }
            }
            false
        }
        ExprKind::Block(stmts, tail) => {
            let mut sub = allowed_free.clone();
            for s in stmts {
                match s {
                    Stmt::Let { pat, value, .. } => {
                        if pat_has_or(pat) || expr_may_need_fiber(g, value, &sub) {
                            return true;
                        }
                        let mut bs = Vec::new();
                        pat.binders(&mut bs);
                        for b in bs {
                            sub.remove(b);
                        }
                    }
                    Stmt::Var { name, value, .. } => {
                        if expr_may_need_fiber(g, value, &sub) {
                            return true;
                        }
                        sub.remove(name);
                    }
                    Stmt::Assign(_, value) | Stmt::Expr(value) => {
                        if expr_may_need_fiber(g, value, &sub) {
                            return true;
                        }
                    }
                    Stmt::Fun { .. } => return true,
                }
            }
            expr_may_need_fiber(g, tail, &sub)
        }
        ExprKind::App { .. } => app_may_need_fiber(g, e, allowed_free),
        _ => true,
    }
}

fn app_may_need_fiber(g: &Gen<'_>, e: &Expr, allowed_free: &HashMap<String, usize>) -> bool {
    let (head, args, piped) = unwind_app(e);
    if args.iter().any(|(_, st)| *st != Stage::Pure) {
        return true;
    }
    if let ExprKind::App {
        stage,
        arg_first: true,
        ..
    } = &e.kind
        && *stage != Stage::Pure
    {
        return true;
    }
    if args
        .iter()
        .any(|(a, _)| expr_may_need_fiber(g, a, allowed_free))
        || piped.is_some_and(|p| expr_may_need_fiber(g, p, allowed_free))
    {
        return true;
    }
    let total = args.len() + usize::from(piped.is_some());
    if let ExprKind::Con(c) = &head.kind
        && c.arity == total
    {
        return false;
    }
    if let ExprKind::Local(name) = &head.kind
        && allowed_free.get(name) == Some(&total)
    {
        return false;
    }
    if let Some(m) = g.scalar_method_head(head)
        && m.arity() == total
    {
        return false;
    }
    if let Some(ob @ (OptBuiltin::IsSome(_) | OptBuiltin::IsNone(_) | OptBuiltin::WithDefault(_))) =
        g.opt_builtin_head(head, total, |idx| {
            args.get(idx)
                .map(|(a, _)| *a)
                .or_else(|| (idx == args.len()).then_some(piped?))
        })
        && ob.arity() == total
    {
        return false;
    }
    true
}

fn unwind_app(e: &Expr) -> (&Expr, Vec<(&Expr, Stage)>, Option<&Expr>) {
    let mut head = e;
    let mut piped = None;
    if let ExprKind::App {
        func,
        arg,
        arg_first: true,
        ..
    } = &e.kind
    {
        piped = Some(arg.as_ref());
        head = func;
    }
    let (head, args) = head.spine();
    (head, args, piped)
}

fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&name)
}

fn pat_has_or(pat: &Pat) -> bool {
    match pat {
        Pat::Or(_) => true,
        Pat::Tuple(xs) | Pat::Con(_, xs) => xs.iter().any(pat_has_or),
        Pat::List(xs, rest) => xs.iter().any(pat_has_or) || rest.as_deref().is_some_and(pat_has_or),
        Pat::Record(fs) => fs.iter().any(|(_, p)| pat_has_or(p)),
        Pat::As(inner, _) => pat_has_or(inner),
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => false,
    }
}
