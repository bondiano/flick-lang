//! Body walker verifying dense collection accesses, non-trapping arithmetic,
//! FP-reduction order, and stride invariants for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Arith, BinOp, NumKind};

use super::header::{
    ParsedHeader, aggregate_alignment, bound_matches_buffer, collection_item_ty, compute_aliasing,
    count_dense_nodes, expr_reads_var, expr_uses_float, is_unit_increment, parse_loop_header,
};
use super::scan::try_prove_byte_scan;
use super::{
    AlignmentProof, DenseBoundExpr, DenseBufferAccess, DenseBufferSummary, DenseCollectionKind,
    DenseElemKind, DenseLoopContext, DenseLoopKind, DenseLoopProof, DenseLoopSkipReason, ExprPath,
    MAX_DENSE_LOOP_NODES, PathStep,
};
use crate::specialize::loop_range_interval::strip_wrappers;
use crate::specialize::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};

pub(super) fn prove_while(
    cond: &SpecExpr,
    body: &SpecExpr,
    loop_id: Option<&str>,
    ctx: &DenseLoopContext<'_>,
) -> Result<DenseLoopProof, DenseLoopSkipReason> {
    let body_nodes = count_dense_nodes(body);
    if body_nodes > MAX_DENSE_LOOP_NODES {
        return Err(DenseLoopSkipReason::BodyTooLarge {
            nodes: body_nodes,
            limit: MAX_DENSE_LOOP_NODES,
        });
    }

    let header = parse_loop_header(cond, ctx).ok_or(DenseLoopSkipReason::NonCanonicalCondition)?;
    if let Some(scan_proof) = try_prove_byte_scan(&header, body, loop_id, ctx, body_nodes)? {
        return Ok(scan_proof);
    }
    if header.stop_cond.is_some() {
        return Err(DenseLoopSkipReason::UnsupportedEarlyExit);
    }

    let mut state = WalkState::new(&header, ctx);
    state.walk_body_root(body)?;
    state.finish(body_nodes)
}

pub(super) fn prove_each(
    source: &SpecExpr,
    elem_binder: &str,
    body: &SpecExpr,
    ctx: &DenseLoopContext<'_>,
) -> Result<DenseLoopProof, DenseLoopSkipReason> {
    let body_nodes = count_dense_nodes(body);
    if body_nodes > MAX_DENSE_LOOP_NODES {
        return Err(DenseLoopSkipReason::BodyTooLarge {
            nodes: body_nodes,
            limit: MAX_DENSE_LOOP_NODES,
        });
    }
    let SpecExprKind::Local(src_var) = &strip_wrappers(source).kind else {
        return Err(DenseLoopSkipReason::NoDenseAccess);
    };
    let elem_kind = collection_item_ty(source.ty.as_ref())
        .and_then(|t| DenseElemKind::from_type_ref(ctx.lang, t))
        .ok_or_else(|| DenseLoopSkipReason::BoxedOrUnsupportedElement {
            buffer: src_var.clone(),
        })?;

    let header = ParsedHeader {
        index_var: String::from("$each_i"),
        len_expr: DenseBoundExpr::BufferLen {
            buffer: src_var.clone(),
            kind: DenseCollectionKind::List,
        },
        bound_var_name: None,
        stop_cond: None,
    };
    let mut state = WalkState::new(&header, ctx);
    state.allow_implicit_step = true;
    state.bound_locals.insert(elem_binder.to_owned());
    state.record_buffer(
        src_var,
        DenseCollectionKind::List,
        elem_kind,
        false,
        AlignmentProof::ElementOnly(elem_kind.natural_align()),
    );
    state.walk_expr(body, &ExprPath::default(), false)?;

    let non_aliasing = compute_aliasing(&state.buffers, ctx);
    let has_int_acc_update = state.has_int_acc_update;
    let buffers: Vec<DenseBufferSummary> = state.buffers.into_values().collect();
    let accesses = state.accesses;
    let alignment_known = aggregate_alignment(&buffers);
    let has_writes = buffers.iter().any(|b| b.has_write);
    let loop_kind = if has_writes {
        DenseLoopKind::Transform
    } else if has_int_acc_update {
        DenseLoopKind::IntReduction
    } else {
        DenseLoopKind::DenseIndexed
    };
    Ok(DenseLoopProof {
        index_var: header.index_var,
        base_var: src_var.clone(),
        len_expr: header.len_expr,
        stride: 1,
        elem_kind,
        non_aliasing,
        alignment_known,
        bounds_proven: true,
        loop_kind,
        has_early_exit: false,
        buffers,
        accesses,
        step_paths: BTreeSet::new(),
        body_nodes,
    })
}

pub(super) struct WalkState<'a> {
    pub(super) header: &'a ParsedHeader,
    pub(super) ctx: &'a DenseLoopContext<'a>,
    pub(super) buffers: BTreeMap<String, DenseBufferSummary>,
    pub(super) accesses: Vec<DenseBufferAccess>,
    pub(super) step_paths: BTreeSet<ExprPath>,
    pub(super) bound_locals: BTreeSet<String>,
    pub(super) step_seen: bool,
    pub(super) allow_implicit_step: bool,
    pub(super) has_int_acc_update: bool,
}

impl<'a> WalkState<'a> {
    fn new(header: &'a ParsedHeader, ctx: &'a DenseLoopContext<'a>) -> Self {
        Self {
            header,
            ctx,
            buffers: BTreeMap::new(),
            accesses: Vec::new(),
            step_paths: BTreeSet::new(),
            bound_locals: BTreeSet::new(),
            step_seen: false,
            allow_implicit_step: false,
            has_int_acc_update: false,
        }
    }

    fn walk_body_root(&mut self, body: &SpecExpr) -> Result<(), DenseLoopSkipReason> {
        let root = strip_wrappers(body);
        let SpecExprKind::Block(stmts, tail) = &root.kind else {
            return Err(DenseLoopSkipReason::NonUnitStride {
                index_var: self.header.index_var.clone(),
            });
        };
        let root_path = ExprPath::default();
        for (idx, stmt) in stmts.iter().enumerate() {
            let p = root_path.child(PathStep::Stmt(u16::try_from(idx).unwrap_or(u16::MAX)));
            self.walk_stmt(stmt, &p, false)?;
        }
        self.walk_expr(tail, &root_path.child(PathStep::Tail), false)
    }

    fn walk_stmt(
        &mut self,
        stmt: &SpecStmt,
        path: &ExprPath,
        nested_branch: bool,
    ) -> Result<(), DenseLoopSkipReason> {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                self.walk_expr(value, path, nested_branch)?;
                if let SpecPat::Bind(n) = pat {
                    self.bound_locals.insert(n.clone());
                }
                Ok(())
            }
            SpecStmt::Assign(name, rhs) if name == &self.header.index_var => {
                if nested_branch || self.step_seen {
                    return Err(DenseLoopSkipReason::MutatedIndexInBody {
                        index_var: name.clone(),
                    });
                }
                if !is_unit_increment(rhs, name) {
                    return Err(DenseLoopSkipReason::NonUnitStride {
                        index_var: name.clone(),
                    });
                }
                self.step_seen = true;
                self.step_paths.insert(path.clone());
                Ok(())
            }
            SpecStmt::Assign(name, rhs) => {
                if self.header.bound_var_name.as_deref() == Some(name.as_str())
                    || self.buffers.contains_key(name)
                {
                    return Err(DenseLoopSkipReason::MutatedBoundOrBuffer { name: name.clone() });
                }
                if expr_uses_float(rhs, self.ctx) && expr_reads_var(rhs, name) {
                    return Err(DenseLoopSkipReason::FloatingPointReductionOrder {
                        acc_var: name.clone(),
                    });
                }
                self.walk_expr(rhs, path, nested_branch)?;
                if expr_reads_var(rhs, name) {
                    self.has_int_acc_update = true;
                }
                Ok(())
            }
            SpecStmt::Expr(e) | SpecStmt::Var { value: e, .. } => {
                self.walk_expr(e, path, nested_branch)
            }
            SpecStmt::Fun { .. } => Err(DenseLoopSkipReason::EffectfulOrSuspending),
        }
    }

    pub(super) fn walk_expr(
        &mut self,
        expr: &SpecExpr,
        path: &ExprPath,
        nested_branch: bool,
    ) -> Result<(), DenseLoopSkipReason> {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _)
            | SpecExprKind::Not(inner)
            | SpecExprKind::Neg(_, inner)
            | SpecExprKind::Ignore(inner) => {
                self.walk_expr(inner, &path.child(PathStep::Inner), nested_branch)
            }
            SpecExprKind::Lit(_) | SpecExprKind::Local(_) => Ok(()),
            SpecExprKind::Var(v) => {
                if v == &self.header.index_var && self.step_seen {
                    return Err(DenseLoopSkipReason::MutatedIndexInBody {
                        index_var: v.clone(),
                    });
                }
                Ok(())
            }
            SpecExprKind::Binary(op, l, r) => {
                if let BinOp::Arith(arith, num) = op {
                    if matches!(arith, Arith::Div | Arith::Rem | Arith::Pow) {
                        return Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                            detail: format!(
                                "arithmetic `{arith:?}` cannot run unguarded in dense SIMD loop"
                            ),
                        });
                    }
                    if matches!(num.kind(), NumKind::Arbitrary) {
                        return Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                            detail: "BigInt arithmetic requires heap allocation".into(),
                        });
                    }
                }
                if matches!(op, BinOp::Concat | BinOp::ListConcat) {
                    return Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                        detail: "collection concatenation allocates inside loop".into(),
                    });
                }
                self.walk_expr(l, &path.child(PathStep::Lhs), nested_branch)?;
                self.walk_expr(r, &path.child(PathStep::Rhs), nested_branch)
            }
            SpecExprKind::If(c, t, e) => {
                self.walk_expr(c, &path.child(PathStep::Cond), true)?;
                self.walk_expr(t, &path.child(PathStep::Then), true)?;
                self.walk_expr(e, &path.child(PathStep::Else), true)
            }
            SpecExprKind::Block(stmts, tail) => {
                for (i, s) in stmts.iter().enumerate() {
                    let p = path.child(PathStep::Stmt(u16::try_from(i).unwrap_or(u16::MAX)));
                    self.walk_stmt(s, &p, nested_branch)?;
                }
                self.walk_expr(tail, &path.child(PathStep::Tail), nested_branch)
            }
            SpecExprKind::Storage(op, args, ev) => self.walk_storage(
                op,
                args,
                ev.as_deref(),
                expr.ty.as_ref(),
                path,
                nested_branch,
            ),
            SpecExprKind::App { .. } => self.walk_app(expr, path, nested_branch),
            SpecExprKind::LoopExit { .. } => Err(DenseLoopSkipReason::UnsupportedEarlyExit),
            SpecExprKind::Perform { .. }
            | SpecExprKind::Handle(_)
            | SpecExprKind::Await(_)
            | SpecExprKind::Task(_)
            | SpecExprKind::Within(..)
            | SpecExprKind::Yield(_)
            | SpecExprKind::Generate { .. }
            | SpecExprKind::CallDirect { .. }
            | SpecExprKind::CallFallback { .. }
            | SpecExprKind::MethodCall { .. }
            | SpecExprKind::Lambda { .. } => Err(DenseLoopSkipReason::EffectfulOrSuspending),
            _ => Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                detail: "unsupported expression inside dense SIMD loop".into(),
            }),
        }
    }

    fn finish(self, body_nodes: usize) -> Result<DenseLoopProof, DenseLoopSkipReason> {
        if !self.step_seen && !self.allow_implicit_step {
            return Err(DenseLoopSkipReason::NonUnitStride {
                index_var: self.header.index_var.clone(),
            });
        }
        if self.buffers.is_empty() {
            return Err(DenseLoopSkipReason::NoDenseAccess);
        }
        let non_aliasing = compute_aliasing(&self.buffers, self.ctx);
        let buffers: Vec<DenseBufferSummary> = self.buffers.into_values().collect();
        let primary = &buffers[0];
        let bounds_proven = self.ctx.known_zero_vars.contains(&self.header.index_var)
            && buffers
                .iter()
                .all(|b| bound_matches_buffer(&self.header.len_expr, &b.var_name));
        let alignment_known = aggregate_alignment(&buffers);
        let has_writes = buffers.iter().any(|b| b.has_write);
        let loop_kind = if has_writes {
            DenseLoopKind::Transform
        } else if self.has_int_acc_update {
            DenseLoopKind::IntReduction
        } else {
            DenseLoopKind::DenseIndexed
        };
        Ok(DenseLoopProof {
            index_var: self.header.index_var.clone(),
            base_var: primary.var_name.clone(),
            len_expr: self.header.len_expr.clone(),
            stride: 1,
            elem_kind: primary.elem_kind,
            non_aliasing,
            alignment_known,
            bounds_proven,
            loop_kind,
            has_early_exit: false,
            buffers,
            accesses: self.accesses,
            step_paths: self.step_paths,
            body_nodes,
        })
    }
}
