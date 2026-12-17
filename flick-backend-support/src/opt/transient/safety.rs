//! Linearity and mutation safety checks for dead-version transient sessions
//! (`docs/formal/transients.md`).

use crate::ir::{Expr, ExprKind, Lit, Module, Pat, Stmt};
use crate::tail::{Calls, Target, has_tail_call, self_call};

use super::ops::match_update_call;
use super::safety_escape::{check_no_mention, check_no_mention_stmt, pat_binds, stmt_shadows};
use super::{CollectionKind, DeclineReason};

/// Checks that `e` threads the linear session variable `name` (`is_var` selects
/// `ExprKind::Var` vs `ExprKind::Local`) through zero or more updates on `coll`
/// without copying, capturing, storing, crossing fibers, or calling unknown code.
/// Returns `Ok(true)` if at least one update on `coll` occurs.
pub(super) fn check_linear_step(
    e: &Expr,
    name: &str,
    is_var: bool,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<bool, DeclineReason> {
    match &e.kind {
        ExprKind::Local(n) if !is_var && n == name => return Ok(false),
        ExprKind::Var(n) if is_var && n == name => return Ok(false),
        _ => {}
    }
    if let Some(upd) = match_update_call(e, builtins, current_module) {
        if upd.collection != coll {
            return Err(DeclineReason::MixedCollection);
        }
        for arg in &upd.args {
            check_no_mention(arg, name, is_var)?;
        }
        let _ = check_linear_step(upd.target, name, is_var, coll, builtins, current_module)?;
        return Ok(true);
    }
    match &e.kind {
        ExprKind::If(cond, then_e, else_e) => {
            check_no_mention(cond, name, is_var)?;
            let a = check_linear_step(then_e, name, is_var, coll, builtins, current_module)?;
            let b = check_linear_step(else_e, name, is_var, coll, builtins, current_module)?;
            Ok(a || b)
        }
        ExprKind::Match(scrut, arms) => {
            check_no_mention(scrut, name, is_var)?;
            let mut any_upd = false;
            for arm in arms {
                if !is_var && pat_binds(&arm.pat, name) {
                    return Err(DeclineReason::MultiUse);
                }
                if let Some(g) = &arm.guard {
                    check_no_mention(g, name, is_var)?;
                }
                any_upd |=
                    check_linear_step(&arm.body, name, is_var, coll, builtins, current_module)?;
            }
            Ok(any_upd)
        }
        ExprKind::Block(stmts, res) => {
            check_linear_block(stmts, res, name, is_var, coll, builtins, current_module)
        }
        _ => {
            check_no_mention(e, name, is_var)?;
            Err(DeclineReason::UnknownCall)
        }
    }
}

fn check_linear_block(
    stmts: &[Stmt],
    res: &Expr,
    name: &str,
    is_var: bool,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<bool, DeclineReason> {
    let mut cur_name = name;
    let mut cur_is_var = is_var;
    let mut any_upd = false;
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Stmt::Let {
            pat: Pat::Bind(alias),
            value,
            ..
        } = stmt
            && check_no_mention(value, cur_name, cur_is_var).is_err()
        {
            let step_upd =
                check_linear_step(value, cur_name, cur_is_var, coll, builtins, current_module)?;
            any_upd |= step_upd;
            for later in &stmts[idx + 1..] {
                check_no_mention_stmt(later, cur_name, cur_is_var)?;
                if stmt_shadows(later, cur_name, cur_is_var) {
                    break;
                }
            }
            check_no_mention(res, cur_name, cur_is_var)?;
            cur_name = alias.as_str();
            cur_is_var = false;
            continue;
        }
        check_no_mention_stmt(stmt, cur_name, cur_is_var)?;
        if stmt_shadows(stmt, cur_name, cur_is_var) {
            return Err(DeclineReason::MultiUse);
        }
    }
    let tail_upd = check_linear_step(res, cur_name, cur_is_var, coll, builtins, current_module)?;
    Ok(any_upd || tail_upd)
}

/// Checks that `stmt` only interacts with `let mut` variable `var` via linear
/// session updates on `coll`. Returns `(updates_seen, inside_loop)`.
pub(super) fn check_mut_stmt(
    stmt: &Stmt,
    var: &str,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<(u32, bool), DeclineReason> {
    match stmt {
        Stmt::Assign(lhs, rhs) if lhs == var => {
            let upd = check_linear_step(rhs, var, true, coll, builtins, current_module)?;
            Ok((u32::from(upd), false))
        }
        Stmt::Expr(e)
        | Stmt::Let {
            pat: Pat::Wild | Pat::Lit(Lit::Unit),
            value: e,
            ..
        } => check_mut_expr(e, var, coll, builtins, current_module),
        _ => {
            check_no_mention_stmt(stmt, var, true)?;
            Ok((0, false))
        }
    }
}

pub(super) fn check_mut_expr(
    e: &Expr,
    var: &str,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<(u32, bool), DeclineReason> {
    if check_no_mention(e, var, true).is_ok() {
        return Ok((0, false));
    }
    match &e.kind {
        ExprKind::Loop { condition, body } => {
            check_no_mention(condition, var, true)?;
            let (u, _) = check_mut_expr(body, var, coll, builtins, current_module)?;
            Ok((u, u > 0))
        }
        ExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                check_no_mention(c, var, true)?;
            }
            let (u, _) = check_mut_expr(body, var, coll, builtins, current_module)?;
            Ok((u, u > 0))
        }
        ExprKind::Generate {
            body,
            strict: true,
            limit,
            ..
        } => {
            if let Some(l) = limit {
                check_no_mention(l, var, true)?;
            }
            check_mut_expr(body, var, coll, builtins, current_module)
        }
        ExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                check_no_mention(s, var, true)?;
            }
            check_no_mention(source, var, true)?;
            let (u, _) = check_mut_expr(body, var, coll, builtins, current_module)?;
            Ok((u, u > 0))
        }
        ExprKind::If(cond, t, f) => {
            check_no_mention(cond, var, true)?;
            let (u1, l1) = check_mut_expr(t, var, coll, builtins, current_module)?;
            let (u2, l2) = check_mut_expr(f, var, coll, builtins, current_module)?;
            Ok((u1 + u2, l1 || l2))
        }
        ExprKind::Match(scrut, arms) => {
            check_no_mention(scrut, var, true)?;
            let (mut total, mut looped) = (0, false);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    check_no_mention(g, var, true)?;
                }
                let (u, l) = check_mut_expr(&arm.body, var, coll, builtins, current_module)?;
                total += u;
                looped |= l;
            }
            Ok((total, looped))
        }
        ExprKind::Block(stmts, res) => {
            check_mut_block(stmts, res, var, coll, builtins, current_module)
        }
        ExprKind::Ignore(inner) => check_mut_expr(inner, var, coll, builtins, current_module),
        _ => {
            check_no_mention(e, var, true)?;
            Ok((0, false))
        }
    }
}

fn check_mut_block(
    stmts: &[Stmt],
    res: &Expr,
    var: &str,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<(u32, bool), DeclineReason> {
    let mut alias: Option<&str> = None;
    let mut total = 0u32;
    let mut looped = false;
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Some(a) = alias {
            match stmt {
                Stmt::Assign(lhs, rhs) if lhs == var => {
                    check_no_mention(rhs, var, true)?;
                    let upd = check_linear_step(rhs, a, false, coll, builtins, current_module)?;
                    for later in &stmts[idx + 1..] {
                        check_no_mention_stmt(later, a, false)?;
                        if stmt_shadows(later, a, false) {
                            break;
                        }
                    }
                    check_no_mention(res, a, false)?;
                    total += u32::from(upd);
                    alias = None;
                    continue;
                }
                Stmt::Let {
                    pat: Pat::Bind(next_a),
                    value,
                    ..
                } if check_no_mention(value, a, false).is_err() => {
                    check_no_mention(value, var, true)?;
                    let upd = check_linear_step(value, a, false, coll, builtins, current_module)?;
                    for later in &stmts[idx + 1..] {
                        check_no_mention_stmt(later, a, false)?;
                        if stmt_shadows(later, a, false) {
                            break;
                        }
                    }
                    check_no_mention(res, a, false)?;
                    total += u32::from(upd);
                    alias = Some(next_a.as_str());
                    continue;
                }
                _ => {
                    check_no_mention_stmt(stmt, var, true)?;
                    check_no_mention_stmt(stmt, a, false)?;
                    if stmt_shadows(stmt, a, false) || stmt_shadows(stmt, var, true) {
                        return Err(DeclineReason::MultiUse);
                    }
                    continue;
                }
            }
        }
        if let Stmt::Let {
            pat: Pat::Bind(a),
            value,
            ..
        } = stmt
            && check_no_mention(value, var, true).is_err()
        {
            let upd = check_linear_step(value, var, true, coll, builtins, current_module)?;
            total += u32::from(upd);
            alias = Some(a.as_str());
            continue;
        }
        let (u, l) = check_mut_stmt(stmt, var, coll, builtins, current_module)?;
        total += u;
        looped |= l;
    }
    if let Some(a) = alias {
        return Err(check_no_mention(res, a, false)
            .err()
            .unwrap_or(DeclineReason::MultiUse));
    }
    let (u, l) = check_mut_expr(res, var, coll, builtins, current_module)?;
    Ok((total + u, looped || l))
}

/// Verifies that a self-tail-recursive function threads parameter `param_name`
/// (at `param_idx`) linearly through every self-tail jump and only leaves the
/// session on non-recursive tail exits.
pub(super) fn check_tail_body(
    e: &Expr,
    members: &[(Target, usize)],
    param_idx: usize,
    param_name: &str,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<bool, DeclineReason> {
    if let Some((_, args)) = self_call(e, members, Calls::Direct) {
        for (i, arg) in args.iter().enumerate() {
            if i != param_idx {
                check_no_mention(arg, param_name, false)?;
            }
        }
        return check_linear_step(
            args[param_idx],
            param_name,
            false,
            coll,
            builtins,
            current_module,
        );
    }
    if !has_tail_call(e, members, Calls::Direct) {
        // Non-recursive exit: the session finishes right before evaluating `e`.
        return Ok(false);
    }
    match &e.kind {
        ExprKind::If(cond, then_e, else_e) => {
            check_no_mention(cond, param_name, false)?;
            let a = check_tail_body(
                then_e,
                members,
                param_idx,
                param_name,
                coll,
                builtins,
                current_module,
            )?;
            let b = check_tail_body(
                else_e,
                members,
                param_idx,
                param_name,
                coll,
                builtins,
                current_module,
            )?;
            Ok(a || b)
        }
        ExprKind::Match(scrut, arms) => {
            check_no_mention(scrut, param_name, false)?;
            let mut any = false;
            for arm in arms {
                if pat_binds(&arm.pat, param_name) {
                    return Err(DeclineReason::MultiUse);
                }
                if let Some(g) = &arm.guard {
                    check_no_mention(g, param_name, false)?;
                }
                any |= check_tail_body(
                    &arm.body,
                    members,
                    param_idx,
                    param_name,
                    coll,
                    builtins,
                    current_module,
                )?;
            }
            Ok(any)
        }
        ExprKind::Block(stmts, res) => check_tail_block(
            stmts,
            res,
            members,
            param_idx,
            param_name,
            coll,
            builtins,
            current_module,
        ),
        _ => {
            check_no_mention(e, param_name, false)?;
            Err(DeclineReason::UnknownCall)
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "internal tail-body block helper")]
fn check_tail_block(
    stmts: &[Stmt],
    res: &Expr,
    members: &[(Target, usize)],
    param_idx: usize,
    param_name: &str,
    coll: CollectionKind,
    builtins: &[&Module],
    current_module: &str,
) -> Result<bool, DeclineReason> {
    let mut cur = param_name;
    let mut any = false;
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Stmt::Let {
            pat: Pat::Bind(alias),
            value,
            ..
        } = stmt
            && check_no_mention(value, cur, false).is_err()
        {
            any |= check_linear_step(value, cur, false, coll, builtins, current_module)?;
            for later in &stmts[idx + 1..] {
                check_no_mention_stmt(later, cur, false)?;
                if stmt_shadows(later, cur, false) {
                    break;
                }
            }
            check_no_mention(res, cur, false)?;
            cur = alias.as_str();
            continue;
        }
        check_no_mention_stmt(stmt, cur, false)?;
        if stmt_shadows(stmt, cur, false) {
            return Err(DeclineReason::MultiUse);
        }
    }
    let tail = check_tail_body(res, members, param_idx, cur, coll, builtins, current_module)?;
    Ok(any || tail)
}
