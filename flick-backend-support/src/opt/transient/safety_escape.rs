//! Escape and free-mention classification for dead-version transient analysis
//! (`docs/formal/transients.md`).

use crate::ir::{Arm, Expr, ExprKind, Handler, Pat, Stmt};

use super::DeclineReason;

#[derive(Clone, Copy)]
enum UseCtx {
    Direct,
    Closure,
    Data,
    Fiber,
    Call,
    Handle,
}

impl UseCtx {
    const fn to_reason(self) -> DeclineReason {
        match self {
            Self::Direct => DeclineReason::MultiUse,
            Self::Closure => DeclineReason::CapturedByClosure,
            Self::Data => DeclineReason::StoredInData,
            Self::Fiber => DeclineReason::CrossesFiber,
            Self::Call => DeclineReason::UnknownCall,
            Self::Handle => DeclineReason::EscapesHandle,
        }
    }

    const fn nest(self, inner: Self) -> Self {
        match self {
            Self::Direct => inner,
            other => other,
        }
    }
}

pub(super) fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut bs = Vec::new();
    pat.binders(&mut bs);
    bs.contains(&name)
}

/// Verifies that `name` (`ExprKind::Local` when `!is_var`, `ExprKind::Var` /
/// `Stmt::Assign` when `is_var`) does not appear free anywhere in `e`.
/// Returns the first offending `DeclineReason` classified by enclosing context.
pub(super) fn check_no_mention(e: &Expr, name: &str, is_var: bool) -> Result<(), DeclineReason> {
    check_no_mention_ctx(e, name, is_var, UseCtx::Direct)
}

pub(super) fn check_no_mention_stmt(
    stmt: &Stmt,
    name: &str,
    is_var: bool,
) -> Result<(), DeclineReason> {
    check_no_mention_stmt_ctx(stmt, name, is_var, UseCtx::Direct)
}

fn check_no_mention_stmt_ctx(
    stmt: &Stmt,
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    match stmt {
        Stmt::Let { value, .. } | Stmt::Var { value, .. } | Stmt::Expr(value) => {
            check_no_mention_ctx(value, name, is_var, ctx)
        }
        Stmt::Assign(lhs, value) => {
            if is_var && lhs == name {
                return Err(ctx.to_reason());
            }
            check_no_mention_ctx(value, name, is_var, ctx.nest(UseCtx::Data))
        }
        Stmt::Fun {
            name: fname, value, ..
        } => {
            if !is_var && fname == name {
                return Ok(());
            }
            check_no_mention_ctx(value, name, is_var, ctx.nest(UseCtx::Closure))
        }
    }
}

fn check_no_mention_ctx(
    e: &Expr,
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    match &e.kind {
        ExprKind::Local(n) if !is_var && n == name => Err(ctx.to_reason()),
        ExprKind::Var(n) if is_var && n == name => Err(ctx.to_reason()),
        ExprKind::Lambda { params, body } => {
            if !is_var && params.iter().any(|p| pat_binds(&p.pat, name)) {
                return Ok(());
            }
            check_no_mention_ctx(body, name, is_var, ctx.nest(UseCtx::Closure))
        }
        ExprKind::Task(inner)
        | ExprKind::Await(inner)
        | ExprKind::Within(_, inner)
        | ExprKind::WithOwnerEvidence(_, inner) => {
            if let ExprKind::WithOwnerEvidence(owner, _) = &e.kind {
                check_no_mention_ctx(owner, name, is_var, ctx.nest(UseCtx::Fiber))?;
            }
            check_no_mention_ctx(inner, name, is_var, ctx.nest(UseCtx::Fiber))
        }
        ExprKind::Generate {
            body,
            strict,
            limit,
            ..
        } => {
            if let Some(lim) = limit {
                check_no_mention_ctx(lim, name, is_var, ctx)?;
            }
            let next_ctx = if *strict {
                ctx
            } else {
                ctx.nest(UseCtx::Closure)
            };
            check_no_mention_ctx(body, name, is_var, next_ctx)
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                check_no_mention_ctx(s, name, is_var, ctx)?;
            }
            check_no_mention_ctx(source, name, is_var, ctx)?;
            if !is_var && pat_binds(pat, name) {
                return Ok(());
            }
            check_no_mention_ctx(body, name, is_var, ctx)
        }
        ExprKind::Record(_)
        | ExprKind::Tuple(_)
        | ExprKind::List(_)
        | ExprKind::Update(_, _)
        | ExprKind::RecordOverlay(_, _)
        | ExprKind::Storage(_) => {
            let mut err = Ok(());
            let next_ctx = ctx.nest(UseCtx::Data);
            e.each_child(&mut |c| {
                if err.is_ok() {
                    err = check_no_mention_ctx(c, name, is_var, next_ctx);
                }
            });
            err
        }
        ExprKind::App { func, arg, .. } => {
            let next_ctx = if matches!(func.spine().0.kind, ExprKind::Con(_)) {
                ctx.nest(UseCtx::Data)
            } else if matches!(func.spine().0.kind, ExprKind::Perform { .. }) {
                ctx.nest(UseCtx::Fiber)
            } else {
                ctx.nest(UseCtx::Call)
            };
            check_no_mention_ctx(func, name, is_var, next_ctx)?;
            check_no_mention_ctx(arg, name, is_var, next_ctx)
        }
        ExprKind::Handle(h) => check_no_mention_handle(h, name, is_var, ctx),
        ExprKind::Match(scrut, arms) => check_no_mention_match(scrut, arms, name, is_var, ctx),
        ExprKind::Block(stmts, res) => {
            for stmt in stmts {
                check_no_mention_stmt_ctx(stmt, name, is_var, ctx)?;
                if stmt_shadows(stmt, name, is_var) {
                    return Ok(());
                }
            }
            check_no_mention_ctx(res, name, is_var, ctx)
        }
        _ => {
            let mut err = Ok(());
            e.each_child(&mut |c| {
                if err.is_ok() {
                    err = check_no_mention_ctx(c, name, is_var, ctx);
                }
            });
            err
        }
    }
}

pub(super) fn stmt_shadows(stmt: &Stmt, name: &str, is_var: bool) -> bool {
    match stmt {
        Stmt::Let { pat, .. } => !is_var && pat_binds(pat, name),
        Stmt::Var { name: v, .. } => is_var && v == name,
        Stmt::Fun { name: f, .. } => !is_var && f == name,
        Stmt::Assign(_, _) | Stmt::Expr(_) => false,
    }
}

fn check_no_mention_handle(
    h: &Handler,
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    let hctx = ctx.nest(UseCtx::Handle);
    for handled in &h.effects {
        for op in &handled.operations {
            check_no_mention_ctx(&op.function, name, is_var, hctx)?;
        }
    }
    check_no_mention_ctx(&h.body, name, is_var, hctx)?;
    if let Some(ret) = &h.ret {
        check_no_mention_ctx(ret, name, is_var, hctx)?;
    }
    for arm in &h.errors {
        if !is_var && pat_binds(&arm.pat, name) {
            continue;
        }
        if let Some(g) = &arm.guard {
            check_no_mention_ctx(g, name, is_var, hctx)?;
        }
        check_no_mention_ctx(&arm.body, name, is_var, hctx)?;
    }
    Ok(())
}

fn check_no_mention_match(
    scrut: &Expr,
    arms: &[Arm],
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    check_no_mention_ctx(scrut, name, is_var, ctx)?;
    for arm in arms {
        if !is_var && pat_binds(&arm.pat, name) {
            continue;
        }
        if let Some(g) = &arm.guard {
            check_no_mention_ctx(g, name, is_var, ctx)?;
        }
        check_no_mention_ctx(&arm.body, name, is_var, ctx)?;
    }
    Ok(())
}
