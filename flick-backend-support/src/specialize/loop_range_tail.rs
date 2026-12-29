//! Self-tail-recursive bounded `Int` invariant proof extending `#2535`.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Arith, BinOp, Num};

use super::loop_range::{
    IntInterval, LoopRangeProof, MAX_SPECIALIZE_LOOP_NODES, ProofCtx, apply_refinement,
    extract_branch_refinement,
};
use super::loop_range_interval::{count_expr_nodes, int_const, strip_wrappers};
use super::{SpecExpr, SpecExprKind, SpecPat, SpecStmt, SymbolId};

/// Attempts to prove a bounded non-negative `Int` invariant for a self-tail-recursive
/// function `self_sym(p_0, ..., p_{n-1}) = body`.
///
/// Returns `Some((param_idx, proof))` only when checking `invariant` once at function
/// entry inductively preserves `invariant` across every self-tail call without signed
/// overflow, negative dividends, or unknown/zero divisors, and authorizes at least
/// one `urem`.
#[must_use]
pub fn prove_self_tail_invariant(
    self_sym: &SymbolId,
    param_names: &[Option<&str>],
    body: &SpecExpr,
) -> Option<(usize, LoopRangeProof)> {
    let body_nodes = count_expr_nodes(body);
    if body_nodes > MAX_SPECIALIZE_LOOP_NODES || param_names.is_empty() {
        return None;
    }
    let mut calls = Vec::new();
    if !collect_self_tail_calls(self_sym, param_names.len(), body, &mut calls) || calls.is_empty() {
        return None;
    }
    let mut candidates: Vec<(usize, i32)> = Vec::new();
    for call_args in &calls {
        for (idx, arg) in call_args.iter().enumerate() {
            if param_names[idx].is_none() {
                continue;
            }
            if let SpecExprKind::Binary(BinOp::Arith(Arith::Rem, Num::Int), _, rhs) =
                &strip_wrappers(arg).kind
                && let Some(d) = int_const(rhs)
                && d > 0
                && !candidates.contains(&(idx, d))
            {
                candidates.push((idx, d));
            }
        }
    }
    let empty_arms = BTreeMap::new();
    for (param_idx, divisor) in candidates {
        let Some(var_name) = param_names[param_idx] else {
            continue;
        };
        let Some(invariant) = IntInterval::range(0, i128::from(divisor) - 1) else {
            continue;
        };
        let mut ctx = ProofCtx::new_local(var_name, invariant, &empty_arms);
        if verify_self_tail_body(&mut ctx, self_sym, param_idx, param_names.len(), body).is_some()
            && ctx.target_updates > 0
            && !ctx.urem_nodes.is_empty()
        {
            return Some((
                param_idx,
                LoopRangeProof {
                    var_name: var_name.to_owned(),
                    invariant,
                    urem_nodes: ctx.urem_nodes,
                    no_wrap_nodes: ctx.no_wrap_nodes,
                    body_nodes,
                },
            ));
        }
    }
    None
}

fn match_self_tail_call<'a>(
    self_sym: &SymbolId,
    arity: usize,
    expr: &'a SpecExpr,
) -> Option<Vec<&'a SpecExpr>> {
    let mut args = Vec::new();
    let mut head = strip_wrappers(expr);
    while let SpecExprKind::App {
        func,
        arg,
        arg_first: false,
        ..
    } = &head.kind
    {
        args.push(arg.as_ref());
        head = strip_wrappers(func);
    }
    args.reverse();
    if args.len() != arity {
        return None;
    }
    match &head.kind {
        SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() && target == self_sym => {
            Some(args)
        }
        _ => None,
    }
}

fn collect_self_tail_calls<'a>(
    self_sym: &SymbolId,
    arity: usize,
    expr: &'a SpecExpr,
    out: &mut Vec<Vec<&'a SpecExpr>>,
) -> bool {
    let inner = strip_wrappers(expr);
    if let Some(args) = match_self_tail_call(self_sym, arity, inner) {
        out.push(args);
        return true;
    }
    match &inner.kind {
        SpecExprKind::If(_, t, e) => {
            collect_self_tail_calls(self_sym, arity, t, out)
                && collect_self_tail_calls(self_sym, arity, e, out)
        }
        SpecExprKind::Block(stmts, tail) => {
            if stmts
                .iter()
                .any(|s| matches!(s, SpecStmt::Var { .. } | SpecStmt::Assign(..)))
            {
                return false;
            }
            collect_self_tail_calls(self_sym, arity, tail, out)
        }
        SpecExprKind::Match(_, arms) => arms
            .iter()
            .all(|a| collect_self_tail_calls(self_sym, arity, &a.body, out)),
        _ => true,
    }
}

fn pat_binds_name(pat: &SpecPat, name: &str) -> bool {
    match pat {
        SpecPat::Bind(n) => n == name,
        SpecPat::As(inner, n) => n == name || pat_binds_name(inner, name),
        SpecPat::Tuple(ps) | SpecPat::Or(ps) | SpecPat::Con { args: ps, .. } => {
            ps.iter().any(|p| pat_binds_name(p, name))
        }
        SpecPat::List(items, rest) => {
            items.iter().any(|p| pat_binds_name(p, name))
                || rest.as_deref().is_some_and(|p| pat_binds_name(p, name))
        }
        SpecPat::Record { fields, .. } => fields.iter().any(|(_, _, p)| pat_binds_name(p, name)),
        SpecPat::Wild | SpecPat::Lit(_) => false,
    }
}

fn verify_self_tail_body(
    ctx: &mut ProofCtx<'_>,
    self_sym: &SymbolId,
    param_idx: usize,
    arity: usize,
    expr: &SpecExpr,
) -> Option<()> {
    let inner = strip_wrappers(expr);
    if let Some(args) = match_self_tail_call(self_sym, arity, inner) {
        let mut temp_urem = BTreeSet::new();
        let mut temp_nw = BTreeMap::new();
        let out = ctx.eval_expr(args[param_idx], &mut temp_urem, &mut temp_nw)?;
        if !ctx.invariant.contains(out) {
            return None;
        }
        ctx.urem_nodes.extend(temp_urem);
        ctx.no_wrap_nodes.extend(temp_nw);
        ctx.target_updates += 1;
        return Some(());
    }
    match &inner.kind {
        SpecExprKind::If(cond, then_br, else_br) => {
            let (then_ref, else_ref) = extract_branch_refinement(cond);
            let mut then_ctx = ctx.clone_envs();
            let mut else_ctx = ctx.clone_envs();
            if apply_refinement(&mut then_ctx, then_ref) {
                verify_self_tail_body(&mut then_ctx, self_sym, param_idx, arity, then_br)?;
                ctx.urem_nodes.extend(then_ctx.urem_nodes);
                ctx.no_wrap_nodes.extend(then_ctx.no_wrap_nodes);
                ctx.target_updates += then_ctx.target_updates;
            }
            if apply_refinement(&mut else_ctx, else_ref) {
                verify_self_tail_body(&mut else_ctx, self_sym, param_idx, arity, else_br)?;
                ctx.urem_nodes.extend(else_ctx.urem_nodes);
                ctx.no_wrap_nodes.extend(else_ctx.no_wrap_nodes);
                ctx.target_updates += else_ctx.target_updates;
            }
            Some(())
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut sub = ctx.clone_envs();
            for s in stmts {
                match s {
                    SpecStmt::Let {
                        pat: SpecPat::Bind(name),
                        value,
                        ..
                    } => {
                        if name == ctx.target_var {
                            return None;
                        }
                        let mut tu = BTreeSet::new();
                        let mut tn = BTreeMap::new();
                        if let Some(iv) = sub.eval_expr(value, &mut tu, &mut tn) {
                            sub.local_env.insert(name.clone(), iv);
                            ctx.urem_nodes.extend(tu);
                            ctx.no_wrap_nodes.extend(tn);
                        } else {
                            sub.local_env.remove(name);
                        }
                    }
                    SpecStmt::Var { .. } | SpecStmt::Assign(..) => return None,
                    SpecStmt::Let { pat, .. } if pat_binds_name(pat, ctx.target_var) => {
                        return None;
                    }
                    _ => {}
                }
            }
            verify_self_tail_body(&mut sub, self_sym, param_idx, arity, tail)?;
            ctx.urem_nodes.extend(sub.urem_nodes);
            ctx.no_wrap_nodes.extend(sub.no_wrap_nodes);
            ctx.target_updates += sub.target_updates;
            Some(())
        }
        SpecExprKind::Match(_, arms) => {
            for arm in arms {
                if pat_binds_name(&arm.pat, ctx.target_var) {
                    return None;
                }
                let mut sub = ctx.clone_envs();
                verify_self_tail_body(&mut sub, self_sym, param_idx, arity, &arm.body)?;
                ctx.urem_nodes.extend(sub.urem_nodes);
                ctx.no_wrap_nodes.extend(sub.no_wrap_nodes);
                ctx.target_updates += sub.target_updates;
            }
            Some(())
        }
        _ => Some(()),
    }
}
