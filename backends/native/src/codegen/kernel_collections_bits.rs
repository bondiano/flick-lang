//! Shared bit-packing, closure signature resolution, and callback-usage
//! helpers for C99 `HashMap`, `Trie`, and `HashRing` kernel lowering.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat, ValueRep};

use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};
use super::unboxed::{emit_box_value, emit_unbox_value};

const VAL_BOOL: u32 = 1;
const VAL_I32: u32 = 2;
const VAL_I64: u32 = 3;
const VAL_F32: u32 = 5;
const VAL_F64: u32 = 6;
const VAL_OBJ: u32 = 7;

pub(super) const fn val_kind_of(ty: LlvmType) -> u32 {
    match ty {
        LlvmType::I1 => VAL_BOOL,
        LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => VAL_I32,
        LlvmType::I64 => VAL_I64,
        LlvmType::F32 => VAL_F32,
        LlvmType::F64 => VAL_F64,
        LlvmType::Ptr | LlvmType::Agg(_) => VAL_OBJ,
    }
}

pub(super) fn callback_uses_second_param(cb_expr: &SpecExpr) -> bool {
    let SpecExprKind::Lambda { params, body } = &strip_wrappers(cb_expr).kind else {
        return true;
    };
    if params.len() < 2 {
        return true;
    }
    match &params[1].pat {
        SpecPat::Wild => false,
        SpecPat::Bind(name) => {
            let mut used = BTreeSet::new();
            collect_used_locals(body, &BTreeMap::new(), &mut used);
            used.contains(name)
        }
        _ => true,
    }
}

impl FnLower<'_> {
    pub(super) fn resolve_closure_sig_2(
        &mut self,
        fn_expr: &SpecExpr,
        fallback: [LlvmType; 3],
    ) -> [LlvmType; 3] {
        let stripped = strip_wrappers(fn_expr);
        let (fun_ps, fun_ret) = match stripped.ty.as_ref() {
            Some(t) => {
                let (ps, r) = split_fun_type(t, 2);
                (ps, Some(r))
            }
            None => (Vec::new(), None),
        };
        if let SpecExprKind::Lambda { params, body } = &stripped.kind
            && params.len() == 2
        {
            let mut out = fallback;
            for (idx, p) in params.iter().enumerate() {
                out[idx] = match &p.rep {
                    ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                    ValueRep::Boxed => LlvmType::Ptr,
                };
            }
            out[2] = match &body.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                ValueRep::Boxed => {
                    if matches!(body.kind, SpecExprKind::Box { .. }) {
                        LlvmType::Ptr
                    } else {
                        body.ty
                            .as_ref()
                            .or(fun_ret.as_ref())
                            .map_or(fallback[2], |t| {
                                llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                            })
                    }
                }
            };
            return out;
        }
        let mut out = fallback;
        for (idx, p) in fun_ps.iter().take(2).enumerate() {
            out[idx] = self.catalog.resolve_type(self.program, p);
        }
        if let Some(r) = fun_ret.as_ref() {
            out[2] = self.catalog.resolve_type(self.program, r);
        }
        out
    }

    pub(super) fn resolve_closure_sig_3(
        &mut self,
        fn_expr: &SpecExpr,
        fallback: [LlvmType; 4],
    ) -> [LlvmType; 4] {
        let stripped = strip_wrappers(fn_expr);
        let (fun_ps, fun_ret) = match stripped.ty.as_ref() {
            Some(t) => {
                let (ps, r) = split_fun_type(t, 3);
                (ps, Some(r))
            }
            None => (Vec::new(), None),
        };
        if let SpecExprKind::Lambda { params, body } = &stripped.kind
            && params.len() == 3
        {
            let mut out = fallback;
            for (idx, p) in params.iter().enumerate() {
                out[idx] = match &p.rep {
                    ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                    ValueRep::Boxed => LlvmType::Ptr,
                };
            }
            out[3] = match &body.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                ValueRep::Boxed => {
                    if matches!(body.kind, SpecExprKind::Box { .. }) {
                        LlvmType::Ptr
                    } else {
                        body.ty
                            .as_ref()
                            .or(fun_ret.as_ref())
                            .map_or(fallback[3], |t| {
                                llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                            })
                    }
                }
            };
            return out;
        }
        if let SpecExprKind::CallDirect { target, .. } = &stripped.kind
            && let Some(sig) = self.sigs.get(target)
            && sig.params.len() == 3
        {
            return [sig.params[0].1, sig.params[1].1, sig.params[2].1, sig.ret];
        }
        let mut out = fallback;
        for (idx, p) in fun_ps.iter().take(3).enumerate() {
            out[idx] = self.catalog.resolve_type(self.program, p);
        }
        if let Some(r) = fun_ret.as_ref() {
            out[3] = self.catalog.resolve_type(self.program, r);
        }
        out
    }

    /// Packs `val` into `(flick_val_kind_t, i64_bits, owned_val_to_release)`.
    pub(super) fn pack_coll_val(&mut self, val: &LlvmVal) -> (u32, String, LlvmVal) {
        match val.ty {
            LlvmType::I1 => {
                let r = self.fw.fresh_reg("pk.b");
                self.fw.emit(&format!("{r} = zext i1 {} to i64", val.repr));
                (VAL_BOOL, r, val.clone())
            }
            LlvmType::I8 | LlvmType::I16 => {
                let r = self.fw.fresh_reg("pk.s");
                self.fw.emit(&format!(
                    "{r} = sext {} {} to i64",
                    val.ty.ir_name(),
                    val.repr
                ));
                (VAL_I32, r, val.clone())
            }
            LlvmType::I32 => {
                let r = self.fw.fresh_reg("pk.i");
                self.fw.emit(&format!("{r} = zext i32 {} to i64", val.repr));
                (VAL_I32, r, val.clone())
            }
            LlvmType::I64 => (VAL_I64, val.repr.clone(), val.clone()),
            LlvmType::F32 => {
                let b32 = self.fw.fresh_reg("pk.f32");
                let r = self.fw.fresh_reg("pk.f32w");
                self.fw
                    .emit(&format!("{b32} = bitcast float {} to i32", val.repr));
                self.fw.emit(&format!("{r} = zext i32 {b32} to i64"));
                (VAL_F32, r, val.clone())
            }
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("pk.f64");
                self.fw
                    .emit(&format!("{r} = bitcast double {} to i64", val.repr));
                (VAL_F64, r, val.clone())
            }
            LlvmType::Ptr => {
                let r = self.fw.fresh_reg("pk.p");
                self.fw
                    .emit(&format!("{r} = ptrtoint ptr {} to i64", val.repr));
                (VAL_OBJ, r, val.clone())
            }
            LlvmType::Agg(_) => {
                let boxed = emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, val);
                let r = self.fw.fresh_reg("pk.ap");
                self.fw
                    .emit(&format!("{r} = ptrtoint ptr {} to i64", boxed.repr));
                (VAL_OBJ, r, boxed)
            }
        }
    }

    /// Unpacks `i64` raw bits from `flick_*_get_raw` into an owned `LlvmVal`.
    pub(super) fn unpack_coll_val(&mut self, bits: &str, target: LlvmType) -> LlvmVal {
        match target {
            LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
                let r = self.fw.fresh_reg("up.i");
                self.fw
                    .emit(&format!("{r} = trunc i64 {bits} to {}", target.ir_name()));
                LlvmVal::new(target, r)
            }
            LlvmType::I64 => LlvmVal::new(LlvmType::I64, bits),
            LlvmType::F32 => {
                let t = self.fw.fresh_reg("up.f32t");
                let r = self.fw.fresh_reg("up.f32");
                self.fw.emit(&format!("{t} = trunc i64 {bits} to i32"));
                self.fw.emit(&format!("{r} = bitcast i32 {t} to float"));
                LlvmVal::new(LlvmType::F32, r)
            }
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("up.f64");
                self.fw.emit(&format!("{r} = bitcast i64 {bits} to double"));
                LlvmVal::new(LlvmType::F64, r)
            }
            LlvmType::Ptr => {
                let r = self.fw.fresh_reg("up.p");
                self.fw.emit(&format!("{r} = inttoptr i64 {bits} to ptr"));
                LlvmVal::new(LlvmType::Ptr, r)
            }
            LlvmType::Agg(_) => {
                let p = self.fw.fresh_reg("up.ap");
                self.fw.emit(&format!("{p} = inttoptr i64 {bits} to ptr"));
                let pval = LlvmVal::new(LlvmType::Ptr, p);
                emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &pval,
                    target,
                    true,
                )
            }
        }
    }

    pub(super) fn unpack_bits_in_fw(
        &mut self,
        fw: &mut FuncWriter,
        bits: &str,
        target: LlvmType,
    ) -> LlvmVal {
        match target {
            LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
                let r = fw.fresh_reg("up.i");
                fw.emit(&format!("{r} = trunc i64 {bits} to {}", target.ir_name()));
                LlvmVal::new(target, r)
            }
            LlvmType::I64 => LlvmVal::new(LlvmType::I64, bits),
            LlvmType::F32 => {
                let t = fw.fresh_reg("up.f32t");
                let r = fw.fresh_reg("up.f32");
                fw.emit(&format!("{t} = trunc i64 {bits} to i32"));
                fw.emit(&format!("{r} = bitcast i32 {t} to float"));
                LlvmVal::new(LlvmType::F32, r)
            }
            LlvmType::F64 => {
                let r = fw.fresh_reg("up.f64");
                fw.emit(&format!("{r} = bitcast i64 {bits} to double"));
                LlvmVal::new(LlvmType::F64, r)
            }
            LlvmType::Ptr => {
                let r = fw.fresh_reg("up.p");
                fw.emit(&format!("{r} = inttoptr i64 {bits} to ptr"));
                LlvmVal::new(LlvmType::Ptr, r)
            }
            LlvmType::Agg(_) => {
                let p = fw.fresh_reg("up.ap");
                fw.emit(&format!("{p} = inttoptr i64 {bits} to ptr"));
                let pval = LlvmVal::new(LlvmType::Ptr, p);
                emit_unbox_value(self.catalog, self.mw, self.rt, fw, &pval, target, true)
            }
        }
    }

    pub(super) fn pack_bits_in_fw(&mut self, fw: &mut FuncWriter, val: &LlvmVal) -> String {
        match val.ty {
            LlvmType::I1 => {
                let r = fw.fresh_reg("pk.b");
                fw.emit(&format!("{r} = zext i1 {} to i64", val.repr));
                r
            }
            LlvmType::I8 | LlvmType::I16 => {
                let r = fw.fresh_reg("pk.s");
                fw.emit(&format!(
                    "{r} = sext {} {} to i64",
                    val.ty.ir_name(),
                    val.repr
                ));
                r
            }
            LlvmType::I32 => {
                let r = fw.fresh_reg("pk.i");
                fw.emit(&format!("{r} = zext i32 {} to i64", val.repr));
                r
            }
            LlvmType::I64 => val.repr.clone(),
            LlvmType::F32 => {
                let b32 = fw.fresh_reg("pk.f32");
                let r = fw.fresh_reg("pk.f32w");
                fw.emit(&format!("{b32} = bitcast float {} to i32", val.repr));
                fw.emit(&format!("{r} = zext i32 {b32} to i64"));
                r
            }
            LlvmType::F64 => {
                let r = fw.fresh_reg("pk.f64");
                fw.emit(&format!("{r} = bitcast double {} to i64", val.repr));
                r
            }
            LlvmType::Ptr => {
                let r = fw.fresh_reg("pk.p");
                fw.emit(&format!("{r} = ptrtoint ptr {} to i64", val.repr));
                r
            }
            LlvmType::Agg(_) => {
                let boxed = emit_box_value(self.catalog, self.mw, self.rt, fw, val);
                let r = fw.fresh_reg("pk.ap");
                fw.emit(&format!("{r} = ptrtoint ptr {} to i64", boxed.repr));
                r
            }
        }
    }

    pub(super) fn coerce_in_fw(
        &mut self,
        fw: &mut FuncWriter,
        val: LlvmVal,
        target: LlvmType,
    ) -> LlvmVal {
        if val.ty == target {
            return val;
        }
        match (val.ty, target) {
            (_, LlvmType::Ptr) => emit_box_value(self.catalog, self.mw, self.rt, fw, &val),
            (LlvmType::Ptr, t) => {
                emit_unbox_value(self.catalog, self.mw, self.rt, fw, &val, t, true)
            }
            _ => val,
        }
    }
}
