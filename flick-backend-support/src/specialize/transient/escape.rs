//! Escape classification and free-mention checking over [`super::super::SpecExpr`].

use crate::opt::transient::DeclineReason;

use super::super::{SpecArm, SpecExpr, SpecExprKind, SpecHandler, SpecPat, SpecStmt};
use super::ops::spec_spine;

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

pub(super) fn spec_pat_binds(pat: &SpecPat, name: &str) -> bool {
    match pat {
        SpecPat::Bind(n) => n == name,
        SpecPat::As(inner, n) => n == name || spec_pat_binds(inner, name),
        SpecPat::Tuple(ps) | SpecPat::Or(ps) => ps.iter().any(|p| spec_pat_binds(p, name)),
        SpecPat::List(ps, rest) => {
            ps.iter().any(|p| spec_pat_binds(p, name))
                || rest.as_deref().is_some_and(|r| spec_pat_binds(r, name))
        }
        SpecPat::Record { fields, .. } => fields.iter().any(|(_, _, p)| spec_pat_binds(p, name)),
        SpecPat::Con { args, .. } => args.iter().any(|p| spec_pat_binds(p, name)),
        SpecPat::Wild | SpecPat::Lit(_) => false,
    }
}

pub(super) fn spec_stmt_shadows(stmt: &SpecStmt, name: &str, is_var: bool) -> bool {
    match stmt {
        SpecStmt::Let { pat, .. } => !is_var && spec_pat_binds(pat, name),
        SpecStmt::Var { name: v, .. } => is_var && v == name,
        SpecStmt::Fun { name: f, .. } => !is_var && f == name,
        SpecStmt::Assign(_, _) | SpecStmt::Expr(_) => false,
    }
}

pub(super) fn check_spec_no_mention(
    e: &SpecExpr,
    name: &str,
    is_var: bool,
) -> Result<(), DeclineReason> {
    check_ctx(e, name, is_var, UseCtx::Direct)
}

pub(super) fn check_spec_no_mention_stmt(
    stmt: &SpecStmt,
    name: &str,
    is_var: bool,
) -> Result<(), DeclineReason> {
    check_stmt_ctx(stmt, name, is_var, UseCtx::Direct)
}

fn check_stmt_ctx(
    stmt: &SpecStmt,
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    match stmt {
        SpecStmt::Let { value, .. } | SpecStmt::Var { value, .. } | SpecStmt::Expr(value) => {
            check_ctx(value, name, is_var, ctx)
        }
        SpecStmt::Assign(lhs, value) => {
            if is_var && lhs == name {
                return Err(ctx.to_reason());
            }
            check_ctx(value, name, is_var, ctx.nest(UseCtx::Data))
        }
        SpecStmt::Fun {
            name: fname, value, ..
        } => {
            if !is_var && fname == name {
                return Ok(());
            }
            check_ctx(value, name, is_var, ctx.nest(UseCtx::Closure))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind escape classification"
)]
fn check_ctx(e: &SpecExpr, name: &str, is_var: bool, ctx: UseCtx) -> Result<(), DeclineReason> {
    match &e.kind {
        SpecExprKind::Local(n) if !is_var && n == name => Err(ctx.to_reason()),
        SpecExprKind::Var(n) if is_var && n == name => Err(ctx.to_reason()),
        SpecExprKind::Lambda { params, body } => {
            if !is_var && params.iter().any(|p| spec_pat_binds(&p.pat, name)) {
                return Ok(());
            }
            check_ctx(body, name, is_var, ctx.nest(UseCtx::Closure))
        }
        SpecExprKind::Task(inner) | SpecExprKind::Await(inner) | SpecExprKind::Within(_, inner) => {
            check_ctx(inner, name, is_var, ctx.nest(UseCtx::Fiber))
        }
        SpecExprKind::WithOwnerEvidence(owner, inner) => {
            check_ctx(owner, name, is_var, ctx.nest(UseCtx::Fiber))?;
            check_ctx(inner, name, is_var, ctx.nest(UseCtx::Fiber))
        }
        SpecExprKind::Generate {
            body,
            strict,
            limit,
            ..
        } => {
            if let Some(lim) = limit {
                check_ctx(lim, name, is_var, ctx)?;
            }
            let next_ctx = if *strict {
                ctx
            } else {
                ctx.nest(UseCtx::Closure)
            };
            check_ctx(body, name, is_var, next_ctx)
        }
        SpecExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                check_ctx(s, name, is_var, ctx)?;
            }
            check_ctx(source, name, is_var, ctx)?;
            if !is_var && spec_pat_binds(pat, name) {
                return Ok(());
            }
            check_ctx(body, name, is_var, ctx)
        }
        SpecExprKind::Record { fields, .. } => {
            let d = ctx.nest(UseCtx::Data);
            for (_, v) in fields {
                check_ctx(v, name, is_var, d)?;
            }
            Ok(())
        }
        SpecExprKind::Tuple(xs) | SpecExprKind::List(xs) => {
            let d = ctx.nest(UseCtx::Data);
            for x in xs {
                check_ctx(x, name, is_var, d)?;
            }
            Ok(())
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            let d = ctx.nest(UseCtx::Data);
            check_ctx(record, name, is_var, d)?;
            for (_, _, _, v) in fields {
                check_ctx(v, name, is_var, d)?;
            }
            Ok(())
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            let d = ctx.nest(UseCtx::Data);
            check_ctx(record, name, is_var, d)?;
            for (_, v) in fields {
                check_ctx(v, name, is_var, d)?;
            }
            Ok(())
        }
        SpecExprKind::RecordOverlay(a, b) => {
            let d = ctx.nest(UseCtx::Data);
            check_ctx(a, name, is_var, d)?;
            check_ctx(b, name, is_var, d)
        }
        SpecExprKind::Storage(_, ops, _) => {
            let d = ctx.nest(UseCtx::Data);
            for x in ops {
                check_ctx(x, name, is_var, d)?;
            }
            Ok(())
        }
        SpecExprKind::App { func, arg, .. } => {
            let head = spec_spine(func).0;
            let next_ctx = match &head.kind {
                SpecExprKind::Construct { .. } => ctx.nest(UseCtx::Data),
                SpecExprKind::Perform { .. } => ctx.nest(UseCtx::Fiber),
                _ => ctx.nest(UseCtx::Call),
            };
            check_ctx(func, name, is_var, next_ctx)?;
            check_ctx(arg, name, is_var, next_ctx)
        }
        SpecExprKind::Handle(h) => check_handle(h, name, is_var, ctx),
        SpecExprKind::Match(s, arms) => check_match(s, arms, name, is_var, ctx),
        SpecExprKind::Block(stmts, res) => {
            for stmt in stmts {
                check_stmt_ctx(stmt, name, is_var, ctx)?;
                if spec_stmt_shadows(stmt, name, is_var) {
                    return Ok(());
                }
            }
            check_ctx(res, name, is_var, ctx)
        }
        SpecExprKind::If(c, t, f) => {
            check_ctx(c, name, is_var, ctx)?;
            check_ctx(t, name, is_var, ctx)?;
            check_ctx(f, name, is_var, ctx)
        }
        SpecExprKind::Binary(_, a, b) => {
            check_ctx(a, name, is_var, ctx)?;
            check_ctx(b, name, is_var, ctx)
        }
        SpecExprKind::Loop { condition, body } => {
            check_ctx(condition, name, is_var, ctx)?;
            check_ctx(body, name, is_var, ctx)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                check_ctx(c, name, is_var, ctx)?;
            }
            check_ctx(body, name, is_var, ctx)
        }
        SpecExprKind::LoopExit { value, .. } => {
            if let Some(v) = value {
                check_ctx(v, name, is_var, ctx)?;
            }
            Ok(())
        }
        SpecExprKind::Box { expr, .. }
        | SpecExprKind::Unbox { expr, .. }
        | SpecExprKind::FieldOffset { record: expr, .. }
        | SpecExprKind::FieldByLabel { record: expr, .. }
        | SpecExprKind::Yield(expr)
        | SpecExprKind::Dicts(expr, _)
        | SpecExprKind::Abstract(_, expr)
        | SpecExprKind::Not(expr)
        | SpecExprKind::Unwrap(expr)
        | SpecExprKind::Neg(_, expr)
        | SpecExprKind::Ignore(expr)
        | SpecExprKind::Lift(expr, _) => check_ctx(expr, name, is_var, ctx),
        SpecExprKind::Dictionary(ms) => {
            let d = ctx.nest(UseCtx::Closure);
            for (_, v) in ms {
                check_ctx(v, name, is_var, d)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn check_handle(
    h: &SpecHandler,
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    let hctx = ctx.nest(UseCtx::Handle);
    for eff in &h.effects {
        for op in &eff.operations {
            check_ctx(&op.function, name, is_var, hctx)?;
        }
    }
    check_ctx(&h.body, name, is_var, hctx)?;
    if let Some(r) = &h.ret {
        check_ctx(r, name, is_var, hctx)?;
    }
    for arm in &h.errors {
        if !is_var && spec_pat_binds(&arm.pat, name) {
            continue;
        }
        if let Some(g) = &arm.guard {
            check_ctx(g, name, is_var, hctx)?;
        }
        check_ctx(&arm.body, name, is_var, hctx)?;
    }
    Ok(())
}

fn check_match(
    scrut: &SpecExpr,
    arms: &[SpecArm],
    name: &str,
    is_var: bool,
    ctx: UseCtx,
) -> Result<(), DeclineReason> {
    check_ctx(scrut, name, is_var, ctx)?;
    for arm in arms {
        if !is_var && spec_pat_binds(&arm.pat, name) {
            continue;
        }
        if let Some(g) = &arm.guard {
            check_ctx(g, name, is_var, ctx)?;
        }
        check_ctx(&arm.body, name, is_var, ctx)?;
    }
    Ok(())
}
