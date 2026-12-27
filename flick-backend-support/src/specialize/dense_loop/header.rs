//! Loop header parsing, aliasing/alignment evidence checks, and AST predicates
//! for [`super`].

use std::collections::BTreeMap;

use flick_ir::{
    Arith, BinOp, IrType, MemoryProperty, Num, NumKind, OwnershipFact, OwnershipSite, StorageOp,
    TypeRef,
};

use super::{
    AliasingProof, AlignmentProof, DenseBoundExpr, DenseBufferSummary, DenseCollectionKind,
    DenseElemKind, DenseLoopContext,
};
use crate::specialize::loop_range_interval::{int_const, strip_wrappers};
use crate::specialize::{SpecExpr, SpecExprKind, SpecStmt};

#[derive(Debug, Clone)]
pub(super) enum StopCond {
    NotFlag(String),
    VarNeg(String),
}

pub(super) struct ParsedHeader {
    pub(super) index_var: String,
    pub(super) len_expr: DenseBoundExpr,
    pub(super) bound_var_name: Option<String>,
    pub(super) stop_cond: Option<StopCond>,
}

pub(super) fn parse_loop_header(
    cond: &SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Option<ParsedHeader> {
    let c = strip_wrappers(cond);
    if let SpecExprKind::Binary(BinOp::And, lhs, rhs) = &c.kind {
        let mut h = parse_upper_bound_cmp(lhs, ctx)?;
        h.stop_cond = parse_stop_cond(rhs);
        h.stop_cond.as_ref()?;
        return Some(h);
    }
    parse_upper_bound_cmp(c, ctx)
}

fn parse_stop_cond(expr: &SpecExpr) -> Option<StopCond> {
    match &strip_wrappers(expr).kind {
        SpecExprKind::Not(inner) => match &strip_wrappers(inner).kind {
            SpecExprKind::Var(flag) => Some(StopCond::NotFlag(flag.clone())),
            _ => None,
        },
        SpecExprKind::Binary(BinOp::Lt, l, r) => {
            if let (SpecExprKind::Var(v), Some(0)) = (&strip_wrappers(l).kind, int_const(r)) {
                Some(StopCond::VarNeg(v.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn parse_upper_bound_cmp(expr: &SpecExpr, ctx: &DenseLoopContext<'_>) -> Option<ParsedHeader> {
    let SpecExprKind::Binary(op, lhs, rhs) = &strip_wrappers(expr).kind else {
        return None;
    };
    let (idx_expr, bound_expr) = match op {
        BinOp::Lt => (lhs.as_ref(), rhs.as_ref()),
        BinOp::Gt => (rhs.as_ref(), lhs.as_ref()),
        _ => return None,
    };
    let SpecExprKind::Var(index_var) = &strip_wrappers(idx_expr).kind else {
        return None;
    };
    let (len_expr, bound_var_name) = parse_bound_expr(bound_expr, ctx)?;
    Some(ParsedHeader {
        index_var: index_var.clone(),
        len_expr,
        bound_var_name,
        stop_cond: None,
    })
}

fn parse_bound_expr(
    expr: &SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Option<(DenseBoundExpr, Option<String>)> {
    let e = strip_wrappers(expr);
    if let Some(k) = int_const(e) {
        return (k >= 0).then_some((DenseBoundExpr::Const(k), None));
    }
    if let SpecExprKind::Local(name) = &e.kind {
        let known_len_of = ctx.known_len_bindings.get(name).cloned();
        return Some((
            DenseBoundExpr::LocalVar {
                name: name.clone(),
                known_len_of,
            },
            Some(name.clone()),
        ));
    }
    if let Some((buffer, kind)) = extract_len_call(e, ctx) {
        return Some((DenseBoundExpr::BufferLen { buffer, kind }, None));
    }
    None
}

fn extract_len_call(
    expr: &SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Option<(String, DenseCollectionKind)> {
    match &strip_wrappers(expr).kind {
        SpecExprKind::Storage(StorageOp::ArrayLength | StorageOp::SlotLength, args, _)
            if args.len() == 1 =>
        {
            let SpecExprKind::Local(buf) = &strip_wrappers(&args[0]).kind else {
                return None;
            };
            Some((buf.clone(), DenseCollectionKind::LocalArray))
        }
        SpecExprKind::App { .. } => {
            let (fmod, fname, args) = unpack_foreign_call(expr, ctx)?;
            if fmod != "flick:rt" || args.len() != 1 {
                return None;
            }
            let SpecExprKind::Local(buf) = &strip_wrappers(args[0]).kind else {
                return None;
            };
            match fname.as_str() {
                "bytesLength" => Some((buf.clone(), DenseCollectionKind::Bytes)),
                "listLength" => Some((buf.clone(), DenseCollectionKind::List)),
                "ownedArraySliceLength" => Some((buf.clone(), DenseCollectionKind::OwnedArray)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn unpack_foreign_call<'a>(
    expr: &'a SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Option<(String, String, Vec<&'a SpecExpr>)> {
    let mut args = Vec::new();
    let mut cur = strip_wrappers(expr);
    while let SpecExprKind::App { func, arg, .. } = &cur.kind {
        args.push(arg.as_ref());
        cur = strip_wrappers(func);
    }
    args.reverse();
    let SpecExprKind::CallForeign { module, name, .. } = &cur.kind else {
        return None;
    };
    let (fmod, fname) = (ctx.foreign_resolver)(module, name)?;
    Some((fmod, fname, args))
}

pub(super) fn is_unit_increment(expr: &SpecExpr, index_var: &str) -> bool {
    let SpecExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), l, r) = &strip_wrappers(expr).kind
    else {
        return false;
    };
    let lhs_i = matches!(&strip_wrappers(l).kind, SpecExprKind::Var(v) if v == index_var);
    let rhs_i = matches!(&strip_wrappers(r).kind, SpecExprKind::Var(v) if v == index_var);
    (lhs_i && int_const(r) == Some(1)) || (rhs_i && int_const(l) == Some(1))
}

pub(super) fn compute_aliasing(
    buffers: &BTreeMap<String, DenseBufferSummary>,
    ctx: &DenseLoopContext<'_>,
) -> AliasingProof {
    let write_bufs: Vec<&DenseBufferSummary> = buffers.values().filter(|b| b.has_write).collect();
    if write_bufs.is_empty() {
        return AliasingProof::ReadOnly;
    }
    if buffers.len() == 1 {
        return AliasingProof::SingleBufferSameIndex;
    }
    let all_disjoint = write_bufs.iter().all(|w| {
        buffers.values().all(|other| {
            w.var_name == other.var_name
                || buffer_is_exclusive(&w.var_name, ctx)
                || buffer_is_exclusive(&other.var_name, ctx)
        })
    });
    if all_disjoint {
        AliasingProof::ProvenDisjoint
    } else {
        AliasingProof::RequiresRuntimeGuard
    }
}

fn buffer_is_exclusive(var_name: &str, ctx: &DenseLoopContext<'_>) -> bool {
    if ctx.fresh_exclusive_buffers.contains(var_name) {
        return true;
    }
    ctx.ownership_evidence.iter().any(|ev| {
        if ev.validate_shape().is_err() {
            return false;
        }
        if let Some(item) = ctx.current_item
            && ev.item != item
        {
            return false;
        }
        let OwnershipFact::ExclusiveAllocation { path } = &ev.fact else {
            return false;
        };
        if !path.is_empty() {
            return false;
        }
        match &ev.site {
            OwnershipSite::AggregateSlot { binding }
            | OwnershipSite::MoveLocal { binding }
            | OwnershipSite::RecordUpdate { binding, .. } => binding == var_name,
            _ => false,
        }
    })
}

pub(super) fn alignment_from_evidence(
    ev: Option<&flick_ir::MemoryEvidence>,
    elem_kind: DenseElemKind,
) -> AlignmentProof {
    let natural = elem_kind.natural_align();
    let Some(m) = ev else {
        return AlignmentProof::ElementOnly(natural);
    };
    let req_align = m.required.iter().find_map(|prop| match prop {
        MemoryProperty::Alignment(a) if a.is_power_of_two() && *a >= natural => Some(*a),
        _ => None,
    });
    match req_align {
        Some(a) => AlignmentProof::Known(a),
        None => AlignmentProof::ElementOnly(natural),
    }
}

pub(super) fn aggregate_alignment(buffers: &[DenseBufferSummary]) -> Option<u32> {
    let mut min_known: Option<u32> = None;
    for b in buffers {
        match b.alignment {
            AlignmentProof::Known(a) => {
                min_known = Some(min_known.map_or(a, |prev| prev.min(a)));
            }
            AlignmentProof::ElementOnly(_) => return None,
        }
    }
    min_known
}

pub(super) fn bound_matches_buffer(bound: &DenseBoundExpr, buf: &str) -> bool {
    match bound {
        DenseBoundExpr::BufferLen { buffer, .. }
        | DenseBoundExpr::LocalVar {
            known_len_of: Some((buffer, _)),
            ..
        } => buffer == buf,
        DenseBoundExpr::LocalVar {
            known_len_of: None, ..
        }
        | DenseBoundExpr::Const(_) => false,
    }
}

pub(super) fn collection_item_ty(ty: Option<&TypeRef>) -> Option<&TypeRef> {
    let IrType::Named { args, .. } = &**ty? else {
        return None;
    };
    args.last()
}

pub(super) fn expr_reads_var(expr: &SpecExpr, target: &str) -> bool {
    match &expr.kind {
        SpecExprKind::Var(v) => v == target,
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => expr_reads_var(l, target) || expr_reads_var(r, target),
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => expr_reads_var(e, target),
        SpecExprKind::If(c, t, e) => {
            expr_reads_var(c, target) || expr_reads_var(t, target) || expr_reads_var(e, target)
        }
        SpecExprKind::Storage(_, args, _) => args.iter().any(|a| expr_reads_var(a, target)),
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| match s {
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Assign(_, value)
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => expr_reads_var(value, target),
            }) || expr_reads_var(tail, target)
        }
        _ => false,
    }
}

pub(super) fn expr_uses_float(expr: &SpecExpr, ctx: &DenseLoopContext<'_>) -> bool {
    if expr
        .ty
        .as_ref()
        .and_then(|t| DenseElemKind::from_type_ref(ctx.lang, t))
        .is_some_and(DenseElemKind::is_float)
    {
        return true;
    }
    match &expr.kind {
        SpecExprKind::Binary(BinOp::Arith(_, num), l, r) => {
            matches!(num.kind(), NumKind::Float { .. })
                || expr_uses_float(l, ctx)
                || expr_uses_float(r, ctx)
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => expr_uses_float(l, ctx) || expr_uses_float(r, ctx),
        SpecExprKind::Neg(num, e) => {
            matches!(num.kind(), NumKind::Float { .. }) || expr_uses_float(e, ctx)
        }
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Ignore(e) => expr_uses_float(e, ctx),
        SpecExprKind::If(c, t, e) => {
            expr_uses_float(c, ctx) || expr_uses_float(t, ctx) || expr_uses_float(e, ctx)
        }
        _ => false,
    }
}

pub(super) fn count_dense_nodes(expr: &SpecExpr) -> usize {
    match &expr.kind {
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        } => 1 + count_dense_nodes(l) + count_dense_nodes(r),
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e) => 1 + count_dense_nodes(e),
        SpecExprKind::If(c, t, e) => {
            1 + count_dense_nodes(c) + count_dense_nodes(t) + count_dense_nodes(e)
        }
        SpecExprKind::Storage(_, args, _) => 1 + args.iter().map(count_dense_nodes).sum::<usize>(),
        SpecExprKind::Block(stmts, tail) => {
            let s: usize = stmts
                .iter()
                .map(|st| match st {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => 1 + count_dense_nodes(value),
                })
                .sum();
            1 + s + count_dense_nodes(tail)
        }
        SpecExprKind::LoopExit { value, .. } => 1 + value.as_deref().map_or(0, count_dense_nodes),
        _ => 1,
    }
}
