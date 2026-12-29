//! Selective CPS IR lowering into compact one-shot continuation frames (`#2532`).
//!
//! Splits control flow ONLY at reachable suspension sites (`Perform` and calls to
//! `may_suspend` functions). Pure subexpressions evaluate directly in SSA registers
//! with zero frame allocations; synchronous completion returns `FLICK_CPS_DONE`
//! directly through the portable out-parameter `ptr %cps.out` (`%flick_cps_res`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};
use flick_ir::StorageOp;

use super::CodegenError;
use super::cps_analyze::effect_op_ids;
use super::cps_pack::{
    collect_stmt_used, emit_cps_ret_done, emit_cps_ret_suspend, ensure_identity_resume,
    pack_val_to_i64, rebuild_app_chain, split_app_chain,
};
use super::cps_split::split_and_continue;
use super::expr::FnLower;
use super::expr_util::expr_kind_name;
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::types::LlvmType;

pub use super::cps_split::emit_cps_definition;

/// Lowers `expr` in selective-CPS tail position writing into `out_ptr` (`%flick_cps_res*`)
/// and terminating the current block with `ret i32 <tag>`.
#[expect(
    clippy::too_many_lines,
    reason = "selective CPS expression split across pure fast-path, perform, call, if, block, binary, match, unary, and handle"
)]
pub fn lower_cps_expr(
    lower: &mut FnLower<'_>,
    expr: &SpecExpr,
    out_ptr: &str,
    expected_ret: LlvmType,
) -> Result<(), CodegenError> {
    let covered: BTreeSet<(String, String)> = lower.inline_handlers.keys().cloned().collect();

    // 0. Pure / direct fast path: zero continuation frames allocated!
    if !lower.cps_plan.expr_may_suspend(expr, &covered) {
        let val = lower.lower_expr_live(expr, &BTreeSet::new())?;
        if !lower.fw.terminated {
            let coerced = lower.coerce(val, expected_ret);
            lower.release_all_owned_and_vars();
            emit_cps_ret_done(
                lower.catalog,
                lower.mw,
                lower.rt,
                &mut lower.fw,
                out_ptr,
                &coerced,
            );
        }
        return Ok(());
    }

    match &expr.kind {
        SpecExprKind::Lift(inner, _)
        | SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. } => {
            lower_cps_expr(lower, inner, out_ptr, expected_ret)
        }
        SpecExprKind::Storage(StorageOp::AtOnce, args, _) if args.len() == 1 => {
            lower_cps_expr(lower, &args[0], out_ptr, expected_ret)
        }
        SpecExprKind::Ignore(inner) => {
            let synth = SpecExpr {
                kind: SpecExprKind::Lit(flick_ir::Lit::Unit),
                span: expr.span,
                ty: expr.ty.clone(),
                rep: expr.rep.clone(),
            };
            split_and_continue(lower, inner, "$cps_ign", &[], &synth, out_ptr, expected_ret)
        }
        SpecExprKind::If(cond, then_br, else_br) => {
            if lower.cps_plan.expr_may_suspend(cond, &covered) {
                let synth = SpecExpr {
                    kind: SpecExprKind::If(
                        Box::new(SpecExpr {
                            kind: SpecExprKind::Local("$cps_cond".into()),
                            span: cond.span,
                            ty: cond.ty.clone(),
                            rep: cond.rep.clone(),
                        }),
                        then_br.clone(),
                        else_br.clone(),
                    ),
                    span: expr.span,
                    ty: expr.ty.clone(),
                    rep: expr.rep.clone(),
                };
                return split_and_continue(
                    lower,
                    cond,
                    "$cps_cond",
                    &[],
                    &synth,
                    out_ptr,
                    expected_ret,
                );
            }
            let mut then_used = BTreeSet::new();
            let mut else_used = BTreeSet::new();
            collect_used_locals(then_br, &lower.direct_closures, &mut then_used);
            collect_used_locals(else_br, &lower.direct_closures, &mut else_used);
            let mut cond_live = then_used.clone();
            cond_live.extend(else_used.iter().cloned());

            let c = lower.lower_expr_live(cond, &cond_live)?;
            let lbl_t = lower.fw.fresh_label("cps.if.t");
            let lbl_e = lower.fw.fresh_label("cps.if.e");
            lower
                .fw
                .emit_term(&format!("br i1 {}, label %{lbl_t}, label %{lbl_e}", c.repr));

            let saved_owned = lower.owned.clone();
            lower.fw.start_block(&lbl_t);
            lower.trim_owned(&then_used);
            lower_cps_expr(lower, then_br, out_ptr, expected_ret)?;

            lower.owned = saved_owned;
            lower.fw.start_block(&lbl_e);
            lower.trim_owned(&else_used);
            lower_cps_expr(lower, else_br, out_ptr, expected_ret)
        }
        SpecExprKind::App { .. } => {
            let (head, args) = split_app_chain(expr);
            if let Some(sidx) = args
                .iter()
                .position(|a| lower.cps_plan.expr_may_suspend(a, &covered))
            {
                let mut new_args: Vec<SpecExpr> = args.iter().map(|a| (*a).clone()).collect();
                let target_arg = args[sidx];
                new_args[sidx] = SpecExpr {
                    kind: SpecExprKind::Local("$cps_arg".into()),
                    span: target_arg.span,
                    ty: target_arg.ty.clone(),
                    rep: target_arg.rep.clone(),
                };
                let synth = rebuild_app_chain(head.clone(), new_args, expr);
                return split_and_continue(
                    lower,
                    target_arg,
                    "$cps_arg",
                    &[],
                    &synth,
                    out_ptr,
                    expected_ret,
                );
            }
            match &head.kind {
                SpecExprKind::Perform { effect, op, .. }
                    if !covered.contains(&(effect.clone(), op.clone())) =>
                {
                    if args.len() > 1 {
                        return Err(CodegenError::at(
                            expr.span,
                            format!("effect `{effect}.{op}` expects at most 1 argument"),
                        ));
                    }
                    let arg_val = if let Some(arg) = args.first() {
                        let raw_arg = match &arg.kind {
                            SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
                            _ => *arg,
                        };
                        lower.lower_expr_live(raw_arg, &BTreeSet::new())?
                    } else {
                        LlvmVal::unit()
                    };
                    emit_leaf_perform(lower, effect, op, &arg_val, out_ptr);
                    Ok(())
                }
                SpecExprKind::CallDirect { target, dicts }
                    if dicts.is_empty() && lower.cps_plan.fn_may_suspend(target) =>
                {
                    let sig = lower
                        .sigs
                        .get(target)
                        .ok_or_else(|| {
                            CodegenError::at(expr.span, format!("unknown function `{target}`"))
                        })?
                        .clone();
                    if args.len() != sig.params.len() {
                        return Err(CodegenError::at(
                            expr.span,
                            format!("arity mismatch calling CPS target `{target}`"),
                        ));
                    }
                    let evaled = lower.eval_args(&args, &sig.params, &BTreeSet::new())?;
                    lower.release_all_owned_and_vars();
                    let mut call_str = String::new();
                    for a in &evaled {
                        let _ = write!(call_str, "{} {}, ", a.ty.ir_name(), a.repr);
                    }
                    let _ = write!(call_str, "ptr {out_ptr}");
                    let tag = lower.fw.fresh_reg("cps.ctag");
                    lower.fw.emit(&format!(
                        "{tag} = call i32 @__flick_cps_{}({call_str})",
                        sig.llvm_name
                    ));
                    lower.fw.emit_term(&format!("ret i32 {tag}"));
                    Ok(())
                }
                _ => Err(CodegenError::at(
                    expr.span,
                    "higher-order suspending application is not yet supported in selective CPS",
                )),
            }
        }
        SpecExprKind::Perform { effect, op, .. } => {
            emit_leaf_perform(lower, effect, op, &LlvmVal::unit(), out_ptr);
            Ok(())
        }
        SpecExprKind::Block(stmts, tail) => {
            lower_cps_block(lower, stmts, tail, out_ptr, expected_ret)
        }
        SpecExprKind::Binary(op, lhs, rhs) => {
            if lower.cps_plan.expr_may_suspend(lhs, &covered) {
                let synth = SpecExpr {
                    kind: SpecExprKind::Binary(
                        *op,
                        Box::new(SpecExpr {
                            kind: SpecExprKind::Local("$cps_lhs".into()),
                            span: lhs.span,
                            ty: lhs.ty.clone(),
                            rep: lhs.rep.clone(),
                        }),
                        rhs.clone(),
                    ),
                    span: expr.span,
                    ty: expr.ty.clone(),
                    rep: expr.rep.clone(),
                };
                split_and_continue(lower, lhs, "$cps_lhs", &[], &synth, out_ptr, expected_ret)
            } else {
                let mut lhs_live = BTreeSet::new();
                collect_used_locals(rhs, &lower.direct_closures, &mut lhs_live);
                let l_val = lower.lower_expr_live(lhs, &lhs_live)?;
                lower.bind_param("$cps_lval".into(), l_val);
                let synth = SpecExpr {
                    kind: SpecExprKind::Binary(
                        *op,
                        Box::new(SpecExpr {
                            kind: SpecExprKind::Local("$cps_lval".into()),
                            span: lhs.span,
                            ty: lhs.ty.clone(),
                            rep: lhs.rep.clone(),
                        }),
                        Box::new(SpecExpr {
                            kind: SpecExprKind::Local("$cps_rhs".into()),
                            span: rhs.span,
                            ty: rhs.ty.clone(),
                            rep: rhs.rep.clone(),
                        }),
                    ),
                    span: expr.span,
                    ty: expr.ty.clone(),
                    rep: expr.rep.clone(),
                };
                split_and_continue(lower, rhs, "$cps_rhs", &[], &synth, out_ptr, expected_ret)
            }
        }
        SpecExprKind::Neg(op, inner) => {
            let synth = SpecExpr {
                kind: SpecExprKind::Neg(
                    *op,
                    Box::new(SpecExpr {
                        kind: SpecExprKind::Local("$cps_u".into()),
                        span: inner.span,
                        ty: inner.ty.clone(),
                        rep: inner.rep.clone(),
                    }),
                ),
                span: expr.span,
                ty: expr.ty.clone(),
                rep: expr.rep.clone(),
            };
            split_and_continue(lower, inner, "$cps_u", &[], &synth, out_ptr, expected_ret)
        }
        SpecExprKind::Not(inner) => {
            let synth = SpecExpr {
                kind: SpecExprKind::Not(Box::new(SpecExpr {
                    kind: SpecExprKind::Local("$cps_u".into()),
                    span: inner.span,
                    ty: inner.ty.clone(),
                    rep: inner.rep.clone(),
                })),
                span: expr.span,
                ty: expr.ty.clone(),
                rep: expr.rep.clone(),
            };
            split_and_continue(lower, inner, "$cps_u", &[], &synth, out_ptr, expected_ret)
        }
        SpecExprKind::Match(scrut, arms) if lower.cps_plan.expr_may_suspend(scrut, &covered) => {
            let synth = SpecExpr {
                kind: SpecExprKind::Match(
                    Box::new(SpecExpr {
                        kind: SpecExprKind::Local("$cps_scrut".into()),
                        span: scrut.span,
                        ty: scrut.ty.clone(),
                        rep: scrut.rep.clone(),
                    }),
                    arms.clone(),
                ),
                span: expr.span,
                ty: expr.ty.clone(),
                rep: expr.rep.clone(),
            };
            split_and_continue(
                lower,
                scrut,
                "$cps_scrut",
                &[],
                &synth,
                out_ptr,
                expected_ret,
            )
        }
        SpecExprKind::Handle(handler) => {
            let val = super::cps_handle::lower_cps_handle(lower, handler, expr, &BTreeSet::new())?;
            if !lower.fw.terminated {
                let coerced = lower.coerce(val, expected_ret);
                lower.release_all_owned_and_vars();
                emit_cps_ret_done(
                    lower.catalog,
                    lower.mw,
                    lower.rt,
                    &mut lower.fw,
                    out_ptr,
                    &coerced,
                );
            }
            Ok(())
        }
        _ => Err(CodegenError::at(
            expr.span,
            format!(
                "expression form `{}` cannot suspend in selective CPS yet",
                expr_kind_name(&expr.kind)
            ),
        )),
    }
}

fn emit_leaf_perform(
    lower: &mut FnLower<'_>,
    effect: &str,
    op: &str,
    arg_val: &LlvmVal,
    out_ptr: &str,
) {
    lower.rt.require_cps(lower.mw);
    ensure_identity_resume(lower.mw);
    let arg_bits = pack_val_to_i64(lower.catalog, lower.mw, lower.rt, &mut lower.fw, arg_val);
    let (eff_id, op_id) = effect_op_ids(effect, op);
    lower.release_all_owned_and_vars();
    let fr = lower.fw.fresh_reg("cps.fr");
    lower.fw.emit(&format!(
        "{fr} = call ptr @flick_cps_frame_alloc(ptr @__flick_cps_id_resume, i32 0, i32 0, ptr null)"
    ));
    lower.fw.emit(&format!(
        "call void @flick_cps_frame_set_suspend(ptr {fr}, i64 {eff_id}, i32 {op_id}, i64 {arg_bits})"
    ));
    emit_cps_ret_suspend(&mut lower.fw, out_ptr, &arg_bits, &fr);
}

pub(super) fn lower_cps_block(
    lower: &mut FnLower<'_>,
    stmts: &[SpecStmt],
    tail: &SpecExpr,
    out_ptr: &str,
    expected_ret: LlvmType,
) -> Result<(), CodegenError> {
    let covered: BTreeSet<(String, String)> = lower.inline_handlers.keys().cloned().collect();

    for (idx, stmt) in stmts.iter().enumerate() {
        if !lower.cps_plan.stmt_may_suspend(stmt, &covered) {
            let mut after = BTreeSet::new();
            collect_used_locals(tail, &lower.direct_closures, &mut after);
            for rest in &stmts[idx + 1..] {
                collect_stmt_used(rest, &lower.direct_closures, &mut after);
            }
            let mut shadowed = BTreeMap::new();
            let mut block_locals = Vec::new();
            lower.lower_stmt_live(
                stmt,
                &after,
                &BTreeSet::new(),
                &mut shadowed,
                &mut block_locals,
            )?;
            if lower.fw.terminated {
                return Ok(());
            }
            lower.trim_owned(&after);
            continue;
        }
        let rest_stmts = &stmts[idx + 1..];
        match stmt {
            SpecStmt::Let {
                pat: SpecPat::Bind(name),
                value,
                ..
            } => {
                return split_and_continue(
                    lower,
                    value,
                    name,
                    rest_stmts,
                    tail,
                    out_ptr,
                    expected_ret,
                );
            }
            SpecStmt::Let {
                pat: SpecPat::Wild,
                value,
                ..
            }
            | SpecStmt::Expr(value) => {
                return split_and_continue(
                    lower,
                    value,
                    "$cps_ign",
                    rest_stmts,
                    tail,
                    out_ptr,
                    expected_ret,
                );
            }
            SpecStmt::Assign(name, value) => {
                let mut synth_stmts = Vec::with_capacity(rest_stmts.len() + 1);
                synth_stmts.push(SpecStmt::Assign(
                    name.clone(),
                    SpecExpr {
                        kind: SpecExprKind::Local("$cps_asn".into()),
                        span: value.span,
                        ty: value.ty.clone(),
                        rep: value.rep.clone(),
                    },
                ));
                synth_stmts.extend_from_slice(rest_stmts);
                return split_and_continue(
                    lower,
                    value,
                    "$cps_asn",
                    &synth_stmts,
                    tail,
                    out_ptr,
                    expected_ret,
                );
            }
            _ => {
                return Err(CodegenError::at(
                    tail.span,
                    "suspending statement form requires simple let/expr binding in selective CPS",
                ));
            }
        }
    }
    lower_cps_expr(lower, tail, out_ptr, expected_ret)
}
