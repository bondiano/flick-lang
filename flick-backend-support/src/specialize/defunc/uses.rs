//! Local continuation escape and call-use analysis for [`super`].

use std::collections::BTreeSet;

use super::summary::ProgramSummaries;
use super::walk::{collect_pat_binders, expr_mentions_local, for_each_child, unwrap_app};
use super::{DefuncSkipReason, strip_lift};
use crate::specialize::{SpecExpr, SpecExprKind, SpecStmt, SymbolId};

#[derive(Debug, Clone, Default)]
pub(super) struct UseSummary {
    pub(super) direct_call_sites: usize,
    pub(super) has_loop_call: bool,
    pub(super) worker_calls: Vec<SymbolId>,
}

pub(super) fn analyze_block_uses(
    name: &str,
    arity: usize,
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
    summaries: &ProgramSummaries,
) -> Result<UseSummary, DefuncSkipReason> {
    let mut out = UseSummary::default();
    for stmt in rest_stmts {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                check_uses_expr(value, name, arity, false, summaries, &mut out)?;
                let mut binders = BTreeSet::new();
                collect_pat_binders(pat, &mut binders);
                if binders.contains(name) {
                    return Ok(out);
                }
            }
            SpecStmt::Var {
                name: var_name,
                value,
                ..
            } => {
                check_uses_expr(value, name, arity, false, summaries, &mut out)?;
                if var_name == name {
                    return Ok(out);
                }
            }
            SpecStmt::Assign(target, value) => {
                if target == name {
                    return Err(DefuncSkipReason::EscapingValue);
                }
                check_uses_expr(value, name, arity, false, summaries, &mut out)?;
            }
            SpecStmt::Expr(value) => {
                check_uses_expr(value, name, arity, false, summaries, &mut out)?;
            }
            SpecStmt::Fun {
                name: fn_name,
                rec,
                value,
                ..
            } => {
                if *rec && fn_name == name {
                    return Ok(out);
                }
                check_uses_expr(value, name, arity, false, summaries, &mut out)?;
                if fn_name == name {
                    return Ok(out);
                }
            }
        }
    }
    check_uses_expr(tail, name, arity, false, summaries, &mut out)?;
    Ok(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind escape and call-use checker"
)]
fn check_uses_expr(
    expr: &SpecExpr,
    name: &str,
    arity: usize,
    in_loop: bool,
    summaries: &ProgramSummaries,
    out: &mut UseSummary,
) -> Result<(), DefuncSkipReason> {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) if n == name => {
            Err(DefuncSkipReason::EscapingValue)
        }
        SpecExprKind::App { .. } => {
            let (head, args) = unwrap_app(expr);
            if matches!(&strip_lift(head).kind, SpecExprKind::Local(n) if n == name) {
                if args.len() != arity {
                    return Err(DefuncSkipReason::PartialAppMismatch);
                }
                out.direct_call_sites += 1;
                out.has_loop_call |= in_loop;
                for a in args {
                    check_uses_expr(a, name, arity, in_loop, summaries, out)?;
                }
                return Ok(());
            }
            if let SpecExprKind::CallDirect { target, dicts } = &strip_lift(head).kind
                && dicts.is_empty()
                && let Some(summary) = summaries.defs.get(target)
                && let Some(worker) = &summary.worker_def
                && args.len() == summary.arity
                && worker.fn_arity == arity
                && matches!(
                    &strip_lift(args[worker.fn_param_idx]).kind,
                    SpecExprKind::Local(n) if n == name
                )
            {
                for (i, a) in args.iter().enumerate() {
                    if i != worker.fn_param_idx {
                        check_uses_expr(a, name, arity, in_loop, summaries, out)?;
                    }
                }
                out.worker_calls.push(target.clone());
                out.has_loop_call = true;
                return Ok(());
            }
            check_uses_expr(head, name, arity, in_loop, summaries, out)?;
            for a in args {
                check_uses_expr(a, name, arity, in_loop, summaries, out)?;
            }
            Ok(())
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        check_uses_expr(value, name, arity, in_loop, summaries, out)?;
                        let mut b = BTreeSet::new();
                        collect_pat_binders(pat, &mut b);
                        if b.contains(name) {
                            return Ok(());
                        }
                    }
                    SpecStmt::Var {
                        name: vn, value, ..
                    } => {
                        check_uses_expr(value, name, arity, in_loop, summaries, out)?;
                        if vn == name {
                            return Ok(());
                        }
                    }
                    SpecStmt::Assign(t, value) => {
                        if t == name {
                            return Err(DefuncSkipReason::EscapingValue);
                        }
                        check_uses_expr(value, name, arity, in_loop, summaries, out)?;
                    }
                    SpecStmt::Expr(v) => check_uses_expr(v, name, arity, in_loop, summaries, out)?,
                    SpecStmt::Fun {
                        name: fn_n,
                        rec,
                        value,
                        ..
                    } => {
                        if *rec && fn_n == name {
                            return Ok(());
                        }
                        check_uses_expr(value, name, arity, in_loop, summaries, out)?;
                        if fn_n == name {
                            return Ok(());
                        }
                    }
                }
            }
            check_uses_expr(tail, name, arity, in_loop, summaries, out)
        }
        SpecExprKind::Match(scrut, arms) => {
            check_uses_expr(scrut, name, arity, in_loop, summaries, out)?;
            for arm in arms {
                let mut b = BTreeSet::new();
                collect_pat_binders(&arm.pat, &mut b);
                if b.contains(name) {
                    continue;
                }
                if let Some(g) = &arm.guard {
                    check_uses_expr(g, name, arity, in_loop, summaries, out)?;
                }
                check_uses_expr(&arm.body, name, arity, in_loop, summaries, out)?;
            }
            Ok(())
        }
        SpecExprKind::Loop { condition, body } => {
            check_uses_expr(condition, name, arity, true, summaries, out)?;
            check_uses_expr(body, name, arity, true, summaries, out)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                check_uses_expr(c, name, arity, true, summaries, out)?;
            }
            check_uses_expr(body, name, arity, true, summaries, out)
        }
        SpecExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if let Some(s) = stop {
                check_uses_expr(s, name, arity, in_loop, summaries, out)?;
            }
            check_uses_expr(source, name, arity, in_loop, summaries, out)?;
            let mut b = BTreeSet::new();
            collect_pat_binders(pat, &mut b);
            if !b.contains(name) {
                check_uses_expr(body, name, arity, true, summaries, out)?;
            }
            Ok(())
        }
        SpecExprKind::Lambda { params, body } => {
            let mut b = BTreeSet::new();
            for p in params {
                collect_pat_binders(&p.pat, &mut b);
            }
            if !b.contains(name) && expr_mentions_local(body, name) {
                return Err(DefuncSkipReason::EscapingValue);
            }
            Ok(())
        }
        SpecExprKind::Handle(_)
        | SpecExprKind::Task(_)
        | SpecExprKind::Await(_)
        | SpecExprKind::Yield(_)
        | SpecExprKind::Within(..)
        | SpecExprKind::Generate { .. }
        | SpecExprKind::Dicts(..)
        | SpecExprKind::Abstract(..) => {
            if expr_mentions_local(expr, name) {
                return Err(DefuncSkipReason::EffectfulOrSuspending);
            }
            Ok(())
        }
        _ => {
            let mut res = Ok(());
            for_each_child(expr, &mut |child| {
                if res.is_ok() {
                    res = check_uses_expr(child, name, arity, in_loop, summaries, out);
                }
            });
            res
        }
    }
}
