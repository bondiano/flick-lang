//! Buffer access verification for [`super::walk::WalkState`].
//!
//! Validates storage operations (`ArrayLoad`/`ArrayStore`/`SlotLoad`/`SlotStore`)
//! and `flick:rt` buffer intrinsics (`bytesAt`/`bytesGet`/`ownedArraySliceGet`/
//! `ownedArraySliceSet`), recording each proved access by its [`ExprPath`].

use flick_ir::{MemoryEvidence, StorageOp, TypeRef};

use super::header::{alignment_from_evidence, collection_item_ty, unpack_foreign_call};
use super::walk::WalkState;
use super::{
    AlignmentProof, DenseBufferAccess, DenseBufferSummary, DenseCollectionKind, DenseElemKind,
    DenseLoopSkipReason, ExprPath, PathStep,
};
use crate::specialize::loop_range_interval::strip_wrappers;
use crate::specialize::{SpecExpr, SpecExprKind};

impl WalkState<'_> {
    pub(super) fn walk_storage(
        &mut self,
        op: &StorageOp,
        args: &[SpecExpr],
        ev: Option<&MemoryEvidence>,
        result_ty: Option<&TypeRef>,
        path: &ExprPath,
        nested_branch: bool,
    ) -> Result<(), DenseLoopSkipReason> {
        if let Some(m) = ev
            && m.validate(op).is_err()
        {
            return Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                detail: "invalid memory evidence on storage operation".into(),
            });
        }
        match (op, args) {
            (StorageOp::ArrayLoad { .. } | StorageOp::SlotLoad { .. }, [arr, idx]) => {
                let buf = self.check_buffer_and_index(arr, idx)?;
                let elem_kind = result_ty
                    .or_else(|| collection_item_ty(arr.ty.as_ref()))
                    .and_then(|t| DenseElemKind::from_type_ref(self.ctx.lang, t))
                    .ok_or_else(|| DenseLoopSkipReason::BoxedOrUnsupportedElement {
                        buffer: buf.clone(),
                    })?;
                let align = alignment_from_evidence(ev, elem_kind);
                self.record_access(
                    path.clone(),
                    buf,
                    DenseCollectionKind::LocalArray,
                    elem_kind,
                    false,
                    false,
                    align,
                );
                Ok(())
            }
            (StorageOp::ArrayStore { .. } | StorageOp::SlotStore { .. }, [arr, idx, val]) => {
                let buf = self.check_buffer_and_index(arr, idx)?;
                let elem_kind = collection_item_ty(arr.ty.as_ref())
                    .or(val.ty.as_ref())
                    .and_then(|t| DenseElemKind::from_type_ref(self.ctx.lang, t))
                    .ok_or_else(|| DenseLoopSkipReason::BoxedOrUnsupportedElement {
                        buffer: buf.clone(),
                    })?;
                let align = alignment_from_evidence(ev, elem_kind);
                self.walk_expr(val, &path.child(PathStep::StorageArg(2)), nested_branch)?;
                self.record_access(
                    path.clone(),
                    buf,
                    DenseCollectionKind::LocalArray,
                    elem_kind,
                    true,
                    false,
                    align,
                );
                Ok(())
            }
            (StorageOp::ArrayLength | StorageOp::SlotLength, [arr])
                if matches!(strip_wrappers(arr).kind, SpecExprKind::Local(_)) =>
            {
                Ok(())
            }
            _ => Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                detail: format!("storage operation `{op:?}` cannot run inside dense SIMD loop"),
            }),
        }
    }

    pub(super) fn walk_app(
        &mut self,
        expr: &SpecExpr,
        path: &ExprPath,
        nested_branch: bool,
    ) -> Result<(), DenseLoopSkipReason> {
        let Some((fmod, fname, args)) = unpack_foreign_call(expr, self.ctx) else {
            return Err(DenseLoopSkipReason::EffectfulOrSuspending);
        };
        if fmod != "flick:rt" {
            return Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                detail: format!("foreign call `{fmod}.{fname}` inside dense loop"),
            });
        }
        match (fname.as_str(), args.as_slice()) {
            ("bytesAt" | "bytesGet", [idx, buf_expr]) => {
                let buf = self.check_buffer_and_index(buf_expr, idx)?;
                self.record_access(
                    path.clone(),
                    buf,
                    DenseCollectionKind::Bytes,
                    DenseElemKind::Byte,
                    false,
                    fname == "bytesGet",
                    AlignmentProof::ElementOnly(1),
                );
                Ok(())
            }
            ("ownedArraySliceGet", [buf_expr, idx]) => {
                let buf = self.check_buffer_and_index(buf_expr, idx)?;
                let elem_kind = collection_item_ty(buf_expr.ty.as_ref())
                    .or(expr.ty.as_ref())
                    .and_then(|t| DenseElemKind::from_type_ref(self.ctx.lang, t))
                    .ok_or_else(|| DenseLoopSkipReason::BoxedOrUnsupportedElement {
                        buffer: buf.clone(),
                    })?;
                self.record_access(
                    path.clone(),
                    buf,
                    DenseCollectionKind::OwnedArray,
                    elem_kind,
                    false,
                    false,
                    AlignmentProof::ElementOnly(elem_kind.natural_align()),
                );
                Ok(())
            }
            ("ownedArraySliceSet", [buf_expr, idx, val]) => {
                let buf = self.check_buffer_and_index(buf_expr, idx)?;
                let elem_kind = collection_item_ty(buf_expr.ty.as_ref())
                    .or(val.ty.as_ref())
                    .and_then(|t| DenseElemKind::from_type_ref(self.ctx.lang, t))
                    .ok_or_else(|| DenseLoopSkipReason::BoxedOrUnsupportedElement {
                        buffer: buf.clone(),
                    })?;
                self.walk_expr(val, &path.child(PathStep::Arg), nested_branch)?;
                self.record_access(
                    path.clone(),
                    buf,
                    DenseCollectionKind::OwnedArray,
                    elem_kind,
                    true,
                    false,
                    AlignmentProof::ElementOnly(elem_kind.natural_align()),
                );
                Ok(())
            }
            (
                "bitAnd"
                | "bitOr"
                | "bitXor"
                | "shiftLeft"
                | "shiftRight"
                | "shiftRightUnsignedInt",
                [a, b],
            ) => {
                self.walk_expr(a, &path.child(PathStep::Lhs), nested_branch)?;
                self.walk_expr(b, &path.child(PathStep::Rhs), nested_branch)
            }
            (
                "bitNot" | "toInt8" | "toInt16" | "toInt32" | "intTruncate" | "toInt64" | "toUInt8"
                | "toUInt16" | "toUInt32" | "toUInt64" | "toFloat32" | "toFloat64",
                [a],
            ) => self.walk_expr(a, &path.child(PathStep::Arg), nested_branch),
            _ => Err(DenseLoopSkipReason::TrappingOrSideEffectingOp {
                detail: format!("non-pure or trapping intrinsic `flick:rt.{fname}`"),
            }),
        }
    }

    pub(super) fn check_buffer_and_index(
        &self,
        buf_expr: &SpecExpr,
        idx_expr: &SpecExpr,
    ) -> Result<String, DenseLoopSkipReason> {
        let SpecExprKind::Local(buf) = &strip_wrappers(buf_expr).kind else {
            return Err(DenseLoopSkipReason::UnprovenBounds {
                buffer: "<expr>".into(),
            });
        };
        if self.bound_locals.contains(buf) {
            return Err(DenseLoopSkipReason::MutatedBoundOrBuffer { name: buf.clone() });
        }
        if self.step_seen {
            return Err(DenseLoopSkipReason::MutatedIndexInBody {
                index_var: self.header.index_var.clone(),
            });
        }
        let SpecExprKind::Var(idx_name) = &strip_wrappers(idx_expr).kind else {
            return Err(DenseLoopSkipReason::UnprovenBounds {
                buffer: buf.clone(),
            });
        };
        if idx_name != &self.header.index_var {
            return Err(DenseLoopSkipReason::UnprovenBounds {
                buffer: buf.clone(),
            });
        }
        Ok(buf.clone())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "records a verified dense buffer access with its structural path and alignment"
    )]
    pub(super) fn record_access(
        &mut self,
        path: ExprPath,
        base_var: String,
        collection: DenseCollectionKind,
        elem_kind: DenseElemKind,
        is_write: bool,
        returns_option: bool,
        alignment: AlignmentProof,
    ) {
        self.record_buffer(&base_var, collection, elem_kind, is_write, alignment);
        self.accesses.push(DenseBufferAccess {
            path,
            base_var,
            collection,
            elem_kind,
            is_write,
            returns_option,
            alignment,
        });
    }

    pub(super) fn record_buffer(
        &mut self,
        var_name: &str,
        collection: DenseCollectionKind,
        elem_kind: DenseElemKind,
        is_write: bool,
        alignment: AlignmentProof,
    ) {
        self.buffers
            .entry(var_name.to_owned())
            .and_modify(|s| {
                if is_write {
                    s.has_write = true;
                } else {
                    s.has_read = true;
                }
                if alignment.bytes() > s.alignment.bytes() {
                    s.alignment = alignment;
                }
            })
            .or_insert(DenseBufferSummary {
                var_name: var_name.to_owned(),
                collection,
                elem_kind,
                has_read: !is_write,
                has_write: is_write,
                alignment,
            });
    }
}
