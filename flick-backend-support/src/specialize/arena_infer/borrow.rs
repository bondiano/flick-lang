//! Conservative callee parameter-borrowing summary (`#2564`).
//!
//! Proves when a specialized function parameter (and any value projected or
//! pattern-matched from it) never escapes via return, closure capture, mutable
//! storage, non-borrowing call, or constructor reconstruction.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{BinOp, TypeRef};

use super::ArenaConfig;
use super::walk::{
    QuickScan, collect_pat_names, expr_mentions_any, flatten_app, is_borrowing_foreign,
    is_scalar_type, quick_scan, unwrap_body,
};
use crate::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecParam, SpecStmt, SpecializedProgram, SymbolId, ValueRep,
};

fn param_type(param: &SpecParam) -> Option<&TypeRef> {
    match &param.rep {
        ValueRep::Unboxed(t) => Some(t),
        ValueRep::Boxed => None,
    }
}

/// Computes a conservative fixpoint callee parameter-borrowing summary.
///
/// Monotonically transitions optimistic `true` entries to `false` until
/// fixpoint; if a pathological program ever exceeded the round cap, any
/// still-changing entries fall back to `false` to preserve soundness.
pub(super) fn compute_param_borrows(
    program: &SpecializedProgram,
    config: &ArenaConfig,
) -> BTreeMap<SymbolId, Vec<bool>> {
    let mut borrows: BTreeMap<SymbolId, Vec<bool>> = BTreeMap::new();
    let mut total_params = 0usize;
    for (sym, def) in &program.definitions {
        let (params, _) = unwrap_body(&def.body);
        total_params += params.len();
        if def.mode != DefMode::Specialized || !def.runtime_dicts.is_empty() {
            borrows.insert(sym.clone(), vec![false; params.len()]);
            continue;
        }
        let mut scan = QuickScan::default();
        quick_scan(&def.body, &mut scan);
        if scan.has_effect_or_suspend {
            borrows.insert(sym.clone(), vec![false; params.len()]);
            continue;
        }
        borrows.insert(sym.clone(), vec![true; params.len()]);
    }

    let max_rounds = total_params.saturating_add(1).min(64);
    let mut converged = false;
    for _round in 0..max_rounds {
        let prev = borrows.clone();
        let mut changed = false;
        for (sym, def) in &program.definitions {
            let (params, body) = unwrap_body(&def.body);
            if params.is_empty() || prev.get(sym).is_none_or(|v| v.iter().all(|&b| !b)) {
                continue;
            }
            let mut next = vec![false; params.len()];
            for (idx, p) in params.iter().enumerate() {
                if !prev[sym][idx] {
                    continue;
                }
                if is_scalar_type(param_type(p), config) {
                    next[idx] = true;
                    continue;
                }
                let mut names = Vec::new();
                collect_pat_names(&p.pat, &mut names);
                if names.len() != 1 {
                    continue;
                }
                next[idx] = !param_may_escape(&names[0], body, &prev);
            }
            if next != prev[sym] {
                changed = true;
                borrows.insert(sym.clone(), next);
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        for v in borrows.values_mut() {
            v.fill(false);
        }
    }
    borrows
}

fn param_may_escape(param: &str, body: &SpecExpr, borrows: &BTreeMap<SymbolId, Vec<bool>>) -> bool {
    let mut tainted = BTreeSet::new();
    tainted.insert(param.to_owned());
    expr_taints_or_escapes(body, &mut tainted, true, borrows)
}

#[expect(
    clippy::too_many_lines,
    reason = "conservative parameter-escape walk over SpecExprKind"
)]
fn expr_taints_or_escapes(
    expr: &SpecExpr,
    tainted: &mut BTreeSet<String>,
    in_escape_pos: bool,
    borrows: &BTreeMap<SymbolId, Vec<bool>>,
) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => in_escape_pos && tainted.contains(n),
        SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            expr_taints_or_escapes(e, tainted, in_escape_pos, borrows)
        }
        SpecExprKind::Not(e) | SpecExprKind::Neg(_, e) | SpecExprKind::Ignore(e) => {
            expr_taints_or_escapes(e, tainted, false, borrows)
        }
        SpecExprKind::Binary(op, l, r) => {
            let esc = matches!(op, BinOp::ListConcat) && in_escape_pos;
            expr_taints_or_escapes(l, tainted, esc, borrows)
                || expr_taints_or_escapes(r, tainted, esc, borrows)
        }
        SpecExprKind::If(c, t, e) => {
            expr_taints_or_escapes(c, tainted, false, borrows)
                || expr_taints_or_escapes(t, tainted, in_escape_pos, borrows)
                || expr_taints_or_escapes(e, tainted, in_escape_pos, borrows)
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = tainted.clone();
            for stmt in stmts {
                match stmt {
                    SpecStmt::Let { pat, value, .. } => {
                        let val_tainted = expr_mentions_any(value, &inner);
                        if expr_taints_or_escapes(value, &mut inner, false, borrows) {
                            return true;
                        }
                        let mut names = Vec::new();
                        collect_pat_names(pat, &mut names);
                        for n in names {
                            if val_tainted {
                                inner.insert(n);
                            } else {
                                inner.remove(&n);
                            }
                        }
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        if expr_taints_or_escapes(value, &mut inner, true, borrows) {
                            return true;
                        }
                        inner.remove(name);
                    }
                    SpecStmt::Assign(_, value) => {
                        if expr_taints_or_escapes(value, &mut inner, true, borrows) {
                            return true;
                        }
                    }
                    SpecStmt::Expr(value) => {
                        if expr_taints_or_escapes(value, &mut inner, false, borrows) {
                            return true;
                        }
                    }
                }
            }
            expr_taints_or_escapes(tail, &mut inner, in_escape_pos, borrows)
        }
        SpecExprKind::Match(scrut, arms) => {
            let scrut_tainted = expr_mentions_any(scrut, tainted);
            if expr_taints_or_escapes(scrut, tainted, false, borrows) {
                return true;
            }
            for arm in arms {
                let mut inner = tainted.clone();
                let mut names = Vec::new();
                collect_pat_names(&arm.pat, &mut names);
                for n in names {
                    if scrut_tainted {
                        inner.insert(n);
                    } else {
                        inner.remove(&n);
                    }
                }
                if let Some(g) = &arm.guard
                    && expr_taints_or_escapes(g, &mut inner, false, borrows)
                {
                    return true;
                }
                if expr_taints_or_escapes(&arm.body, &mut inner, in_escape_pos, borrows) {
                    return true;
                }
            }
            false
        }
        SpecExprKind::App { .. } => {
            let (head, args) = flatten_app(expr);
            match &head.kind {
                SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                    let target_borrows = borrows.get(target);
                    for (idx, a) in args.iter().enumerate() {
                        let arg_borrows = target_borrows
                            .and_then(|v| v.get(idx))
                            .copied()
                            .unwrap_or(false);
                        if expr_taints_or_escapes(a, tainted, !arg_borrows, borrows) {
                            return true;
                        }
                    }
                    false
                }
                SpecExprKind::CallForeign { module, name, .. } => {
                    let arg_esc = !is_borrowing_foreign(module, name);
                    args.iter()
                        .any(|a| expr_taints_or_escapes(a, tainted, arg_esc, borrows))
                }
                SpecExprKind::Construct { .. } => args
                    .iter()
                    .any(|a| expr_taints_or_escapes(a, tainted, in_escape_pos, borrows)),
                _ => {
                    expr_taints_or_escapes(head, tainted, true, borrows)
                        || args
                            .iter()
                            .any(|a| expr_taints_or_escapes(a, tainted, true, borrows))
                }
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => es
            .iter()
            .any(|e| expr_taints_or_escapes(e, tainted, in_escape_pos, borrows)),
        SpecExprKind::Record { fields, .. } => fields
            .iter()
            .any(|(_, e)| expr_taints_or_escapes(e, tainted, in_escape_pos, borrows)),
        SpecExprKind::RecordOverlay(l, r) => {
            expr_taints_or_escapes(l, tainted, in_escape_pos, borrows)
                || expr_taints_or_escapes(r, tainted, in_escape_pos, borrows)
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            expr_taints_or_escapes(record, tainted, in_escape_pos, borrows)
                || fields
                    .iter()
                    .any(|(_, _, _, e)| expr_taints_or_escapes(e, tainted, in_escape_pos, borrows))
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            expr_taints_or_escapes(record, tainted, in_escape_pos, borrows)
                || fields
                    .iter()
                    .any(|(_, e)| expr_taints_or_escapes(e, tainted, in_escape_pos, borrows))
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = tainted.clone();
            for p in params {
                let mut names = Vec::new();
                collect_pat_names(&p.pat, &mut names);
                for n in names {
                    inner.remove(&n);
                }
            }
            expr_mentions_any(body, &inner)
        }
        SpecExprKind::Loop { condition, body } => {
            expr_taints_or_escapes(condition, tainted, false, borrows)
                || expr_taints_or_escapes(body, tainted, false, borrows)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_taints_or_escapes(c, tainted, false, borrows))
                || expr_taints_or_escapes(body, tainted, false, borrows)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            expr_taints_or_escapes(v, tainted, true, borrows)
        }
        SpecExprKind::Each { source, body, .. } => {
            expr_taints_or_escapes(source, tainted, false, borrows)
                || expr_taints_or_escapes(body, tainted, false, borrows)
        }
        _ => false,
    }
}
