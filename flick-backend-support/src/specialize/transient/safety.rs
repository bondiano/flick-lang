//! Linear step and mutable-variable safety checks over [`super::super::SpecExpr`].

use std::collections::BTreeMap;

use flick_ir::Lit;

use crate::opt::transient::{CollectionKind, DeclineReason};

use super::super::{SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SymbolId};
use super::escape::{
    check_spec_no_mention, check_spec_no_mention_stmt, spec_pat_binds, spec_stmt_shadows,
};
use super::ops::match_spec_update_call;

pub(super) fn check_spec_linear_step(
    e: &SpecExpr,
    name: &str,
    is_var: bool,
    coll: CollectionKind,
    defs: &BTreeMap<SymbolId, SpecializedDef>,
    current_module: &str,
) -> Result<bool, DeclineReason> {
    match &e.kind {
        SpecExprKind::Local(n) if !is_var && n == name => return Ok(false),
        SpecExprKind::Var(n) if is_var && n == name => return Ok(false),
        _ => {}
    }
    if let Some(upd) = match_spec_update_call(e, defs, current_module) {
        if upd.collection != coll {
            return Err(DeclineReason::MixedCollection);
        }
        for arg in &upd.args {
            check_spec_no_mention(arg, name, is_var)?;
        }
        let _ = check_spec_linear_step(upd.target, name, is_var, coll, defs, current_module)?;
        return Ok(true);
    }
    match &e.kind {
        SpecExprKind::If(cond, then_br, else_br) => {
            check_spec_no_mention(cond, name, is_var)?;
            let then_upd =
                check_spec_linear_step(then_br, name, is_var, coll, defs, current_module)?;
            let else_upd =
                check_spec_linear_step(else_br, name, is_var, coll, defs, current_module)?;
            Ok(then_upd || else_upd)
        }
        SpecExprKind::Match(s, arms) => {
            check_spec_no_mention(s, name, is_var)?;
            let mut any = false;
            for arm in arms {
                if !is_var && spec_pat_binds(&arm.pat, name) {
                    return Err(DeclineReason::MultiUse);
                }
                if let Some(g) = &arm.guard {
                    check_spec_no_mention(g, name, is_var)?;
                }
                any |= check_spec_linear_step(&arm.body, name, is_var, coll, defs, current_module)?;
            }
            Ok(any)
        }
        SpecExprKind::Block(stmts, res) => {
            let mut cur = name;
            let mut cur_var = is_var;
            let mut any = false;
            for (idx, stmt) in stmts.iter().enumerate() {
                if let SpecStmt::Let {
                    pat: SpecPat::Bind(alias),
                    value,
                    ..
                } = stmt
                    && check_spec_no_mention(value, cur, cur_var).is_err()
                {
                    any |= check_spec_linear_step(value, cur, cur_var, coll, defs, current_module)?;
                    for later in &stmts[idx + 1..] {
                        check_spec_no_mention_stmt(later, cur, cur_var)?;
                        if spec_stmt_shadows(later, cur, cur_var) {
                            break;
                        }
                    }
                    check_spec_no_mention(res, cur, cur_var)?;
                    cur = alias.as_str();
                    cur_var = false;
                    continue;
                }
                check_spec_no_mention_stmt(stmt, cur, cur_var)?;
                if spec_stmt_shadows(stmt, cur, cur_var) {
                    return Err(DeclineReason::MultiUse);
                }
            }
            let tail = check_spec_linear_step(res, cur, cur_var, coll, defs, current_module)?;
            Ok(any || tail)
        }
        _ => {
            check_spec_no_mention(e, name, is_var)?;
            Err(DeclineReason::UnknownCall)
        }
    }
}

pub(super) fn check_spec_mut_stmt(
    stmt: &SpecStmt,
    var: &str,
    coll: CollectionKind,
    defs: &BTreeMap<SymbolId, SpecializedDef>,
    current_module: &str,
) -> Result<(u32, bool), DeclineReason> {
    match stmt {
        SpecStmt::Assign(lhs, rhs) if lhs == var => {
            let upd = check_spec_linear_step(rhs, var, true, coll, defs, current_module)?;
            Ok((u32::from(upd), false))
        }
        SpecStmt::Expr(e)
        | SpecStmt::Let {
            pat: SpecPat::Wild | SpecPat::Lit(Lit::Unit),
            value: e,
            ..
        } => check_spec_mut_expr(e, var, coll, defs, current_module),
        _ => {
            check_spec_no_mention_stmt(stmt, var, true)?;
            Ok((0, false))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "checks loops, branches, matches, and aliased blocks for linear let-mut updates"
)]
pub(super) fn check_spec_mut_expr(
    e: &SpecExpr,
    var: &str,
    coll: CollectionKind,
    defs: &BTreeMap<SymbolId, SpecializedDef>,
    current_module: &str,
) -> Result<(u32, bool), DeclineReason> {
    if check_spec_no_mention(e, var, true).is_ok() {
        return Ok((0, false));
    }
    match &e.kind {
        SpecExprKind::Loop { condition, body } => {
            check_spec_no_mention(condition, var, true)?;
            let (u, _) = check_spec_mut_expr(body, var, coll, defs, current_module)?;
            Ok((u, u > 0))
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                check_spec_no_mention(c, var, true)?;
            }
            let (u, _) = check_spec_mut_expr(body, var, coll, defs, current_module)?;
            Ok((u, u > 0))
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                check_spec_no_mention(s, var, true)?;
            }
            check_spec_no_mention(source, var, true)?;
            let (u, _) = check_spec_mut_expr(body, var, coll, defs, current_module)?;
            Ok((u, u > 0))
        }
        SpecExprKind::If(c, t, f) => {
            check_spec_no_mention(c, var, true)?;
            let (u1, l1) = check_spec_mut_expr(t, var, coll, defs, current_module)?;
            let (u2, l2) = check_spec_mut_expr(f, var, coll, defs, current_module)?;
            Ok((u1 + u2, l1 || l2))
        }
        SpecExprKind::Match(s, arms) => {
            check_spec_no_mention(s, var, true)?;
            let (mut total, mut looped) = (0, false);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    check_spec_no_mention(g, var, true)?;
                }
                let (u, l) = check_spec_mut_expr(&arm.body, var, coll, defs, current_module)?;
                total += u;
                looped |= l;
            }
            Ok((total, looped))
        }
        SpecExprKind::Block(stmts, res) => {
            let mut alias: Option<&str> = None;
            let (mut total, mut looped) = (0u32, false);
            for (idx, stmt) in stmts.iter().enumerate() {
                if let Some(a) = alias {
                    if let SpecStmt::Assign(lhs, rhs) = stmt
                        && lhs == var
                    {
                        check_spec_no_mention(rhs, var, true)?;
                        let u = check_spec_linear_step(rhs, a, false, coll, defs, current_module)?;
                        for later in &stmts[idx + 1..] {
                            check_spec_no_mention_stmt(later, a, false)?;
                            if spec_stmt_shadows(later, a, false) {
                                break;
                            }
                        }
                        check_spec_no_mention(res, a, false)?;
                        total += u32::from(u);
                        alias = None;
                        continue;
                    }
                    check_spec_no_mention_stmt(stmt, var, true)?;
                    check_spec_no_mention_stmt(stmt, a, false)?;
                    continue;
                }
                if let SpecStmt::Let {
                    pat: SpecPat::Bind(a),
                    value,
                    ..
                } = stmt
                    && check_spec_no_mention(value, var, true).is_err()
                {
                    let u = check_spec_linear_step(value, var, true, coll, defs, current_module)?;
                    total += u32::from(u);
                    alias = Some(a.as_str());
                    continue;
                }
                let (u, l) = check_spec_mut_stmt(stmt, var, coll, defs, current_module)?;
                total += u;
                looped |= l;
            }
            if let Some(a) = alias {
                return Err(check_spec_no_mention(res, a, false)
                    .err()
                    .unwrap_or(DeclineReason::MultiUse));
            }
            let (u, l) = check_spec_mut_expr(res, var, coll, defs, current_module)?;
            Ok((total + u, looped || l))
        }
        SpecExprKind::Ignore(inner) => check_spec_mut_expr(inner, var, coll, defs, current_module),
        _ => {
            check_spec_no_mention(e, var, true)?;
            Ok((0, false))
        }
    }
}
