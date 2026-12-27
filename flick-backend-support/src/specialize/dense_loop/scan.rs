//! Early-exit `Bytes` scan proof extraction (byte search, UTF-8 ASCII prefix,
//! and JSON delimiter/escape scans) for [`super`].

use std::collections::BTreeSet;

use flick_ir::{BinOp, Lit};

use super::header::{
    ParsedHeader, StopCond, bound_matches_buffer, is_unit_increment, unpack_foreign_call,
};
use super::{
    AliasingProof, AlignmentProof, BytePred, ByteScanExit, ByteScanPlan, DenseBufferAccess,
    DenseBufferSummary, DenseCollectionKind, DenseElemKind, DenseLoopContext, DenseLoopKind,
    DenseLoopProof, DenseLoopSkipReason, ExprPath, MAX_SCAN_PREDICATES, PathStep,
};
use crate::specialize::loop_range_interval::{int_const, strip_wrappers};
use crate::specialize::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};

#[expect(
    clippy::too_many_lines,
    reason = "matches early-exit byte search, UTF-8 ASCII prefix, and JSON delimiter loop shapes"
)]
pub(super) fn try_prove_byte_scan(
    header: &ParsedHeader,
    body: &SpecExpr,
    loop_id: Option<&str>,
    ctx: &DenseLoopContext<'_>,
    body_nodes: usize,
) -> Result<Option<DenseLoopProof>, DenseLoopSkipReason> {
    let SpecExprKind::Block(stmts, tail) = &strip_wrappers(body).kind else {
        return Ok(None);
    };
    if !matches!(strip_wrappers(tail).kind, SpecExprKind::Lit(Lit::Unit))
        && !matches!(strip_wrappers(tail).kind, SpecExprKind::If(..))
    {
        return Ok(None);
    }

    let mut idx = 0usize;
    let mut byte_local: Option<(String, String, ExprPath)> = None;
    if let Some(SpecStmt::Let {
        pat: SpecPat::Bind(bname),
        value,
        ..
    }) = stmts.first()
        && let Some(buf) = match_bytes_at(value, &header.index_var, ctx)
    {
        byte_local = Some((bname.clone(), buf, ExprPath(vec![PathStep::Stmt(0)])));
        idx = 1;
    }

    let (if_expr, trailing_stmts) = match stmts.get(idx) {
        Some(SpecStmt::Expr(e)) if matches!(strip_wrappers(e).kind, SpecExprKind::If(..)) => {
            (strip_wrappers(e), &stmts[idx + 1..])
        }
        None if matches!(strip_wrappers(tail).kind, SpecExprKind::If(..)) => {
            (strip_wrappers(tail), &[][..])
        }
        _ => return Ok(None),
    };
    let SpecExprKind::If(pred_expr, hit_br, miss_br) = &if_expr.kind else {
        return Ok(None);
    };

    let exit_kind = if let Some(exit) = match_break_index(hit_br, &header.index_var, loop_id) {
        if header.stop_cond.is_some() {
            return Ok(None);
        }
        exit
    } else if let Some(stop) = &header.stop_cond
        && let Some(exit) = match_assign_stop(hit_br, &header.index_var, stop)
    {
        exit
    } else {
        return Ok(None);
    };

    let step_ok = if trailing_stmts.is_empty() {
        check_step_expr(miss_br, &header.index_var)
    } else if trailing_stmts.len() == 1
        && matches!(strip_wrappers(miss_br).kind, SpecExprKind::Lit(Lit::Unit))
    {
        check_step_stmt(&trailing_stmts[0], &header.index_var)
    } else {
        return Ok(None);
    };
    if !step_ok {
        return Err(DenseLoopSkipReason::NonUnitStride {
            index_var: header.index_var.clone(),
        });
    }

    let mut found_buf = byte_local.as_ref().map(|(_, b, _)| b.clone());
    let mut preds = Vec::new();
    let local_name = byte_local.as_ref().map(|(n, _, _)| n.as_str());
    if !extract_byte_predicates(
        pred_expr,
        local_name,
        &header.index_var,
        &mut found_buf,
        &mut preds,
        ctx,
    ) || preds.is_empty()
        || preds.len() > MAX_SCAN_PREDICATES
    {
        return Ok(None);
    }
    let Some(buf_var) = found_buf else {
        return Ok(None);
    };

    for p in &preds {
        if let BytePred::EqLocal(v) = p
            && (v == &header.index_var || Some(v.as_str()) == local_name)
        {
            return Err(DenseLoopSkipReason::MutatedBoundOrBuffer { name: v.clone() });
        }
    }

    let access_path = byte_local.map_or_else(|| ExprPath(vec![PathStep::Cond]), |(_, _, p)| p);
    let bounds_proven = ctx.known_zero_vars.contains(&header.index_var)
        && bound_matches_buffer(&header.len_expr, &buf_var);

    Ok(Some(DenseLoopProof {
        index_var: header.index_var.clone(),
        base_var: buf_var.clone(),
        len_expr: header.len_expr.clone(),
        stride: 1,
        elem_kind: DenseElemKind::Byte,
        non_aliasing: AliasingProof::ReadOnly,
        alignment_known: None,
        bounds_proven,
        loop_kind: DenseLoopKind::ByteScan(ByteScanPlan {
            buffer_var: buf_var.clone(),
            predicates: preds,
            exit_kind,
        }),
        has_early_exit: true,
        buffers: vec![DenseBufferSummary {
            var_name: buf_var.clone(),
            collection: DenseCollectionKind::Bytes,
            elem_kind: DenseElemKind::Byte,
            has_read: true,
            has_write: false,
            alignment: AlignmentProof::ElementOnly(1),
        }],
        accesses: vec![DenseBufferAccess {
            path: access_path,
            base_var: buf_var,
            collection: DenseCollectionKind::Bytes,
            elem_kind: DenseElemKind::Byte,
            is_write: false,
            returns_option: false,
            alignment: AlignmentProof::ElementOnly(1),
        }],
        step_paths: BTreeSet::new(),
        body_nodes,
    }))
}

fn match_bytes_at(expr: &SpecExpr, index_var: &str, ctx: &DenseLoopContext<'_>) -> Option<String> {
    let (fmod, fname, args) = unpack_foreign_call(expr, ctx)?;
    if fmod != "flick:rt" || fname != "bytesAt" || args.len() != 2 {
        return None;
    }
    let SpecExprKind::Var(idx) = &strip_wrappers(args[0]).kind else {
        return None;
    };
    if idx != index_var {
        return None;
    }
    let SpecExprKind::Local(buf) = &strip_wrappers(args[1]).kind else {
        return None;
    };
    Some(buf.clone())
}

fn match_break_index(
    expr: &SpecExpr,
    index_var: &str,
    loop_id: Option<&str>,
) -> Option<ByteScanExit> {
    let want_id = loop_id?;
    let e = strip_wrappers(expr);
    let exit = match &e.kind {
        SpecExprKind::LoopExit { id, value } => (id, value),
        SpecExprKind::Block(stmts, tail) if stmts.is_empty() => {
            if let SpecExprKind::LoopExit { id, value } = &strip_wrappers(tail).kind {
                (id, value)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    if exit.0 != want_id {
        return None;
    }
    let val = strip_wrappers(exit.1.as_deref()?);
    if matches!(&val.kind, SpecExprKind::Var(v) if v == index_var) {
        return Some(ByteScanExit::BreakIndex {
            loop_id: want_id.to_owned(),
            wrap_some: false,
        });
    }
    if let SpecExprKind::App { func, arg, .. } = &val.kind
        && matches!(&strip_wrappers(func).kind, SpecExprKind::Construct { ctor, .. } if ctor.name == "Some")
        && matches!(&strip_wrappers(arg).kind, SpecExprKind::Var(v) if v == index_var)
    {
        return Some(ByteScanExit::BreakIndex {
            loop_id: want_id.to_owned(),
            wrap_some: true,
        });
    }
    None
}

fn match_assign_stop(expr: &SpecExpr, index_var: &str, stop: &StopCond) -> Option<ByteScanExit> {
    let SpecExprKind::Block(stmts, tail) = &strip_wrappers(expr).kind else {
        return None;
    };
    if !matches!(strip_wrappers(tail).kind, SpecExprKind::Lit(Lit::Unit)) {
        return None;
    }
    match stop {
        StopCond::VarNeg(res_var) => {
            if let [SpecStmt::Assign(name, rhs)] = stmts.as_slice()
                && name == res_var
                && matches!(&strip_wrappers(rhs).kind, SpecExprKind::Var(v) if v == index_var)
            {
                return Some(ByteScanExit::AssignAndStop {
                    result_var: res_var.clone(),
                    stop_flag: None,
                });
            }
            None
        }
        StopCond::NotFlag(flag) => {
            if let [
                SpecStmt::Assign(res_var, rhs1),
                SpecStmt::Assign(flag_name, rhs2),
            ] = stmts.as_slice()
                && flag_name == flag
                && matches!(&strip_wrappers(rhs1).kind, SpecExprKind::Var(v) if v == index_var)
                && matches!(
                    strip_wrappers(rhs2).kind,
                    SpecExprKind::Lit(Lit::Bool(true))
                )
            {
                return Some(ByteScanExit::AssignAndStop {
                    result_var: res_var.clone(),
                    stop_flag: Some(flag.clone()),
                });
            }
            None
        }
    }
}

fn check_step_expr(expr: &SpecExpr, index_var: &str) -> bool {
    let SpecExprKind::Block(stmts, tail) = &strip_wrappers(expr).kind else {
        return false;
    };
    if !matches!(strip_wrappers(tail).kind, SpecExprKind::Lit(Lit::Unit)) || stmts.len() != 1 {
        return false;
    }
    check_step_stmt(&stmts[0], index_var)
}

fn check_step_stmt(stmt: &SpecStmt, index_var: &str) -> bool {
    let SpecStmt::Assign(name, rhs) = stmt else {
        return false;
    };
    name == index_var && is_unit_increment(rhs, index_var)
}

fn extract_byte_predicates(
    expr: &SpecExpr,
    byte_local: Option<&str>,
    index_var: &str,
    buf_out: &mut Option<String>,
    preds: &mut Vec<BytePred>,
    ctx: &DenseLoopContext<'_>,
) -> bool {
    let e = strip_wrappers(expr);
    if let SpecExprKind::Binary(BinOp::Or, l, r) = &e.kind {
        return extract_byte_predicates(l, byte_local, index_var, buf_out, preds, ctx)
            && extract_byte_predicates(r, byte_local, index_var, buf_out, preds, ctx);
    }
    let SpecExprKind::Binary(op, lhs, rhs) = &e.kind else {
        return false;
    };
    if *op == BinOp::NotEq
        && int_const(rhs) == Some(0)
        && let Some((fmod, fname, args)) = unpack_foreign_call(lhs, ctx)
        && fmod == "flick:rt"
        && fname == "bitAnd"
        && args.len() == 2
        && is_byte_operand(args[0], byte_local, index_var, buf_out, ctx)
        && let Some(mask) = int_const(args[1]).and_then(|v| u8::try_from(v).ok())
        && mask >= 1
    {
        preds.push(BytePred::BitAndNonZero(mask));
        return true;
    }

    let (norm_op, other) = if is_byte_operand(lhs, byte_local, index_var, buf_out, ctx) {
        (*op, rhs.as_ref())
    } else if is_byte_operand(rhs, byte_local, index_var, buf_out, ctx) {
        let flipped = match op {
            BinOp::Eq => BinOp::Eq,
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            _ => return false,
        };
        (flipped, lhs.as_ref())
    } else {
        return false;
    };

    if let Some(k) = int_const(other).and_then(|v| u8::try_from(v).ok()) {
        let pred = match norm_op {
            BinOp::Eq => BytePred::EqConst(k),
            BinOp::Lt if k >= 1 => BytePred::LtConst(k),
            BinOp::Le if k <= 254 => BytePred::LeConst(k),
            BinOp::Gt if k <= 254 => BytePred::GtConst(k),
            BinOp::Ge if k >= 1 => BytePred::GeConst(k),
            _ => return false,
        };
        preds.push(pred);
        return true;
    }
    if norm_op == BinOp::Eq
        && let SpecExprKind::Local(needle) = &strip_wrappers(other).kind
    {
        preds.push(BytePred::EqLocal(needle.clone()));
        return true;
    }
    false
}

fn is_byte_operand(
    expr: &SpecExpr,
    byte_local: Option<&str>,
    index_var: &str,
    buf_out: &mut Option<String>,
    ctx: &DenseLoopContext<'_>,
) -> bool {
    let e = strip_wrappers(expr);
    if let Some(bname) = byte_local
        && matches!(&e.kind, SpecExprKind::Local(n) if n == bname)
    {
        return true;
    }
    if let Some(buf) = match_bytes_at(e, index_var, ctx) {
        if let Some(existing) = buf_out {
            return *existing == buf;
        }
        *buf_out = Some(buf);
        return true;
    }
    false
}
