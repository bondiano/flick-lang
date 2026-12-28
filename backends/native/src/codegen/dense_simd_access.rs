//! Hoisted dense buffer element loads/stores, lexical scope tracking, and
//! `Each` vectorization hooks for [`super::dense_simd`].

use std::collections::BTreeSet;

use flick_backend_support::specialize::dense_loop::{
    DenseCollectionKind, DenseLoopContext, prove_dense_each_loop,
};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};
use flick_ir::{Arith, BinOp, Lit, Num, StorageOp};

use super::CodegenError;
use super::dense_simd::{HoistedBuffer, alloc_loop_vectorize_meta};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::types::LlvmType;

fn mem_ir_type(ty: LlvmType) -> &'static str {
    match ty {
        LlvmType::I1 | LlvmType::I8 => "i8",
        LlvmType::I16 => "i16",
        LlvmType::I32 => "i32",
        LlvmType::I64 => "i64",
        LlvmType::F32 => "float",
        LlvmType::F64 => "double",
        LlvmType::Ptr | LlvmType::Agg(_) => "ptr",
    }
}

impl FnLower<'_> {
    /// Updates lexical dense-loop scope facts (`zero_vars`, `len_bindings`, `fresh_buffers`).
    pub(super) fn track_dense_stmt(&mut self, stmt: &SpecStmt) {
        match stmt {
            SpecStmt::Var { name, value, .. } => {
                if matches!(strip_spec(value).kind, SpecExprKind::Lit(Lit::Int(0))) {
                    self.dense_scope.zero_vars.insert(name.clone());
                } else {
                    self.dense_scope.zero_vars.remove(name);
                }
            }
            SpecStmt::Assign(name, _) => {
                self.dense_scope.zero_vars.remove(name);
            }
            SpecStmt::Let {
                pat: SpecPat::Bind(name),
                value,
                ..
            } => {
                self.dense_scope.len_bindings.remove(name);
                self.dense_scope.fresh_buffers.remove(name);
                let v = strip_spec(value);
                if let Some(len_info) = self.match_len_expr(v) {
                    self.dense_scope.len_bindings.insert(name.clone(), len_info);
                }
                if self.is_fresh_buffer_alloc(v) {
                    self.dense_scope.fresh_buffers.insert(name.clone());
                }
                if let SpecExprKind::Local(src) = &v.kind {
                    self.dense_scope.fresh_buffers.remove(src);
                }
                if let Some((fmod, fname, args)) = self.match_foreign_app(v)
                    && fmod == "flick:rt"
                    && matches!(fname.as_str(), "ownedArrayAsSlice" | "ownedArraySplitAt")
                    && let Some(first) = args.first()
                    && let SpecExprKind::Local(src) = &strip_spec(first).kind
                {
                    self.dense_scope.fresh_buffers.remove(src);
                }
            }
            _ => {}
        }
    }

    fn match_len_expr(&self, expr: &SpecExpr) -> Option<(String, DenseCollectionKind)> {
        match &expr.kind {
            SpecExprKind::Storage(StorageOp::ArrayLength | StorageOp::SlotLength, args, _)
                if args.len() == 1 =>
            {
                let SpecExprKind::Local(buf) = &strip_spec(&args[0]).kind else {
                    return None;
                };
                Some((buf.clone(), DenseCollectionKind::LocalArray))
            }
            SpecExprKind::App { .. } => {
                let (fmod, fname, args) = self.match_foreign_app(expr)?;
                if fmod != "flick:rt" || args.len() != 1 {
                    return None;
                }
                let SpecExprKind::Local(buf) = &strip_spec(args[0]).kind else {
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

    fn is_fresh_buffer_alloc(&self, expr: &SpecExpr) -> bool {
        match &expr.kind {
            SpecExprKind::Storage(
                StorageOp::ArrayMake { .. } | StorageOp::ArrayFromList { .. },
                _,
                _,
            )
            | SpecExprKind::List(_) => true,
            SpecExprKind::App { .. } => self
                .match_foreign_app(expr)
                .is_some_and(|(m, n, _)| m == "flick:rt" && n == "ownedArrayMake"),
            _ => false,
        }
    }

    fn match_foreign_app<'e>(
        &self,
        expr: &'e SpecExpr,
    ) -> Option<(String, String, Vec<&'e SpecExpr>)> {
        let mut args = Vec::new();
        let mut cur = strip_spec(expr);
        while let SpecExprKind::App { func, arg, .. } = &cur.kind {
            args.push(arg.as_ref());
            cur = strip_spec(func);
        }
        args.reverse();
        let SpecExprKind::CallForeign { module, name, .. } = &cur.kind else {
            return None;
        };
        let (fmod, fname) = self.lookup_foreign_binding(module, name)?;
        Some((fmod, fname, args))
    }

    /// Intercepts `Local.Array` `ArrayLoad`/`ArrayStore` inside an active dense fast loop.
    pub(super) fn try_lower_dense_storage_access(
        &mut self,
        op: &StorageOp,
        args: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if self.active_dense_loop.is_none() {
            return Ok(None);
        }
        match (op, args) {
            (StorageOp::ArrayLoad { .. } | StorageOp::SlotLoad { .. }, [arr_expr, idx_expr]) => {
                let SpecExprKind::Local(buf) = &strip_spec(arr_expr).kind else {
                    return Ok(None);
                };
                let Some(hb) = self
                    .active_dense_loop
                    .as_ref()
                    .and_then(|dl| dl.hoisted.get(buf))
                    .cloned()
                else {
                    return Ok(None);
                };
                let idx = self.lower_expr_live(idx_expr, live_after)?;
                let loaded = emit_hoisted_load(self, &hb, &idx);
                let target_ty = whole
                    .ty
                    .as_ref()
                    .map_or(hb.elem_ty, |t| self.catalog.resolve_type(self.program, t));
                Ok(Some(self.coerce(loaded, target_ty)))
            }
            (
                StorageOp::ArrayStore { .. } | StorageOp::SlotStore { .. },
                [arr_expr, idx_expr, val_expr],
            ) => {
                let SpecExprKind::Local(buf) = &strip_spec(arr_expr).kind else {
                    return Ok(None);
                };
                let Some(hb) = self
                    .active_dense_loop
                    .as_ref()
                    .and_then(|dl| dl.hoisted.get(buf))
                    .cloned()
                else {
                    return Ok(None);
                };
                let idx = self.lower_expr_live(idx_expr, live_after)?;
                let val = self.lower_expr_live(val_expr, live_after)?;
                let coerced = self.coerce(val, hb.elem_ty);
                emit_hoisted_store(self, &hb, &idx, &coerced);
                Ok(Some(LlvmVal::unit()))
            }
            _ => Ok(None),
        }
    }

    /// Intercepts `Bytes`/`OwnedArray`/`List` foreign element accesses inside an active dense fast
    /// loop BEFORE evaluating collection arguments so zero retain/release or C calls enter the loop.
    pub(super) fn try_lower_dense_foreign_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if self.active_dense_loop.is_none() {
            return Ok(None);
        }
        let Some((fmod, fname)) = self.lookup_foreign_binding(module, name) else {
            return Ok(None);
        };
        if fmod != "flick:rt" {
            return Ok(None);
        }
        match (fname.as_str(), args) {
            ("bytesAt" | "bytesGet", [idx_expr, buf_expr]) => {
                let SpecExprKind::Local(buf) = &strip_spec(buf_expr).kind else {
                    return Ok(None);
                };
                let Some(hb) = self
                    .active_dense_loop
                    .as_ref()
                    .and_then(|dl| dl.hoisted.get(buf))
                    .cloned()
                else {
                    return Ok(None);
                };
                let idx = self.lower_expr_live(idx_expr, live_after)?;
                let raw = emit_hoisted_load(self, &hb, &idx);
                let b32 = self.fw.fresh_reg("db32");
                self.fw
                    .emit(&format!("{b32} = zext i8 {} to i32", raw.repr));
                let val = LlvmVal::new(LlvmType::I32, b32);
                if fname == "bytesGet" {
                    Ok(Some(self.emit_option_some(val, whole.ty.as_ref())))
                } else {
                    Ok(Some(val))
                }
            }
            ("ownedArraySliceGet", [buf_expr, idx_expr]) => {
                let SpecExprKind::Local(buf) = &strip_spec(buf_expr).kind else {
                    return Ok(None);
                };
                let Some(hb) = self
                    .active_dense_loop
                    .as_ref()
                    .and_then(|dl| dl.hoisted.get(buf))
                    .cloned()
                else {
                    return Ok(None);
                };
                let idx = self.lower_expr_live(idx_expr, live_after)?;
                Ok(Some(emit_hoisted_load(self, &hb, &idx)))
            }
            ("ownedArraySliceSet", [buf_expr, idx_expr, val_expr]) => {
                let SpecExprKind::Local(buf) = &strip_spec(buf_expr).kind else {
                    return Ok(None);
                };
                let Some(hb) = self
                    .active_dense_loop
                    .as_ref()
                    .and_then(|dl| dl.hoisted.get(buf))
                    .cloned()
                else {
                    return Ok(None);
                };
                let idx = self.lower_expr_live(idx_expr, live_after)?;
                let val = self.lower_expr_live(val_expr, live_after)?;
                let coerced = self.coerce(val, hb.elem_ty);
                emit_hoisted_store(self, &hb, &idx, &coerced);
                Ok(Some(LlvmVal::unit()))
            }
            _ => Ok(None),
        }
    }

    /// Returns `true` when `expr` is the proven non-wrapping induction increment `i + 1`.
    pub(super) fn is_dense_index_step_expr(&self, expr: &SpecExpr) -> bool {
        let Some(dl) = &self.active_dense_loop else {
            return false;
        };
        let SpecExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), l, r) = &expr.kind else {
            return false;
        };
        let idx = dl.proof.index_var.as_str();
        let l_is_i = matches!(&strip_spec(l).kind, SpecExprKind::Var(v) if v == idx);
        let r_is_i = matches!(&strip_spec(r).kind, SpecExprKind::Var(v) if v == idx);
        let l_is_1 = matches!(strip_spec(l).kind, SpecExprKind::Lit(Lit::Int(1)));
        let r_is_1 = matches!(strip_spec(r).kind, SpecExprKind::Lit(Lit::Int(1)));
        (l_is_i && r_is_1) || (r_is_i && l_is_1)
    }

    /// Proves whether a flat `List` `Each` loop may carry LLVM loop-vectorize metadata.
    pub(super) fn dense_each_vector_meta(
        &mut self,
        source: &SpecExpr,
        pat: &SpecPat,
        body: &SpecExpr,
    ) -> Option<u32> {
        if !self.dense_simd_enabled {
            return None;
        }
        let SpecPat::Bind(elem_binder) = pat else {
            return None;
        };
        let ok = {
            let resolver = |m: &str, n: &str| self.lookup_foreign_binding(m, n);
            let ctx = DenseLoopContext {
                known_zero_vars: &self.dense_scope.zero_vars,
                known_len_bindings: &self.dense_scope.len_bindings,
                fresh_exclusive_buffers: &self.dense_scope.fresh_buffers,
                ownership_evidence: self.ownership_evidence,
                current_item: self.current_item.as_deref(),
                lang: &self.program.lang,
                foreign_resolver: &resolver,
            };
            prove_dense_each_loop(source, elem_binder, body, &ctx).is_ok()
        };
        if !ok {
            return None;
        }
        let en = self.rt.profile.simd_vector_enabled();
        Some(alloc_loop_vectorize_meta(
            self.mw,
            en,
            if en { 2 } else { 1 },
        ))
    }
}

pub(super) fn emit_hoisted_load(
    lower: &mut FnLower<'_>,
    hb: &HoistedBuffer,
    idx: &LlvmVal,
) -> LlvmVal {
    let sz = lower.rt.profile.usize_ir();
    let idx_ext = if sz == "i64" {
        let r = lower.fw.fresh_reg("diext");
        lower
            .fw
            .emit(&format!("{r} = zext i32 {} to i64", idx.repr));
        r
    } else {
        idx.repr.clone()
    };
    let mty = mem_ir_type(hb.elem_ty);
    let slot = lower.fw.fresh_reg("dslot");
    lower.fw.emit(&format!(
        "{slot} = getelementptr inbounds {mty}, ptr {}, {sz} {idx_ext}",
        hb.data_ptr
    ));
    let alias = match hb.alias_meta {
        Some((s, n)) => format!(", !alias.scope !{s}, !noalias !{n}"),
        None => String::new(),
    };
    let raw = lower.fw.fresh_reg("dval");
    lower.fw.emit(&format!(
        "{raw} = load {mty}, ptr {slot}, align {}{alias}",
        hb.align
    ));
    if hb.elem_ty == LlvmType::I1 {
        let b = lower.fw.fresh_reg("dbool");
        lower.fw.emit(&format!("{b} = trunc i8 {raw} to i1"));
        LlvmVal::new(LlvmType::I1, b)
    } else {
        LlvmVal::new(hb.elem_ty, raw)
    }
}

pub(super) fn emit_hoisted_store(
    lower: &mut FnLower<'_>,
    hb: &HoistedBuffer,
    idx: &LlvmVal,
    val: &LlvmVal,
) {
    let sz = lower.rt.profile.usize_ir();
    let idx_ext = if sz == "i64" {
        let r = lower.fw.fresh_reg("diext");
        lower
            .fw
            .emit(&format!("{r} = zext i32 {} to i64", idx.repr));
        r
    } else {
        idx.repr.clone()
    };
    let mty = mem_ir_type(hb.elem_ty);
    let slot = lower.fw.fresh_reg("dslot");
    lower.fw.emit(&format!(
        "{slot} = getelementptr inbounds {mty}, ptr {}, {sz} {idx_ext}",
        hb.data_ptr
    ));
    let alias = match hb.alias_meta {
        Some((s, n)) => format!(", !alias.scope !{s}, !noalias !{n}"),
        None => String::new(),
    };
    let store_repr = if hb.elem_ty == LlvmType::I1 {
        let b = lower.fw.fresh_reg("dbools");
        lower.fw.emit(&format!("{b} = zext i1 {} to i8", val.repr));
        b
    } else {
        val.repr.clone()
    };
    lower.fw.emit(&format!(
        "store {mty} {store_repr}, ptr {slot}, align {}{alias}",
        hb.align
    ));
}

fn strip_spec(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}
