//! Loop callback preparation/invocation and hoisted array element load/store
//! helpers shared across dense `List.*` lowering modules.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::closure::{lower_closure_call, lower_direct_lambda};
use super::collections::{
    emit_array_element_load, emit_array_element_store, emit_raw_data_load, emit_raw_data_store,
};
use super::escape::DirectClosure;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_unbox_value};

pub(super) fn strip_wrappers(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}

pub(super) enum LoopCallback {
    DirectLambda(DirectClosure),
    DirectFn {
        llvm_name: String,
        param_ty: LlvmType,
        ret_ty: LlvmType,
    },
    Closure {
        val: LlvmVal,
        release: bool,
    },
}

impl FnLower<'_> {
    pub(super) fn prepare_unary_callback(
        &mut self,
        cb_expr: &SpecExpr,
        cb_live: &BTreeSet<String>,
    ) -> Result<LoopCallback, CodegenError> {
        let stripped = strip_wrappers(cb_expr);
        if let SpecExprKind::Lambda { params, body } = &stripped.kind
            && params.len() == 1
        {
            let dc = lower_direct_lambda(self, params, body, stripped)?;
            if !dc.may_fail {
                return Ok(LoopCallback::DirectLambda(dc));
            }
        }
        if let SpecExprKind::CallDirect { target, dicts } = &stripped.kind
            && dicts.is_empty()
            && let Some(sig) = self.sigs.get(target)
            && sig.params.len() == 1
            && !self.fn_may_fail(target)
        {
            return Ok(LoopCallback::DirectFn {
                llvm_name: sig.llvm_name.clone(),
                param_ty: sig.params[0].1,
                ret_ty: sig.ret,
            });
        }
        let (val, release) = self.borrow_expr(cb_expr, cb_live)?;
        Ok(LoopCallback::Closure { val, release })
    }

    pub(super) fn invoke_unary_callback(
        &mut self,
        cb: &LoopCallback,
        arg: LlvmVal,
        ret_ty: LlvmType,
    ) -> LlvmVal {
        match cb {
            LoopCallback::DirectLambda(dc) => {
                let mut call_args = String::new();
                for (idx, (cname, cty)) in dc.captures.iter().enumerate() {
                    if idx > 0 {
                        call_args.push_str(", ");
                    }
                    let cv = self
                        .locals
                        .get(cname)
                        .cloned()
                        .unwrap_or_else(LlvmVal::unit);
                    let cc = self.coerce(cv, *cty);
                    if self.catalog.is_managed(cc.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &cc);
                    }
                    let _ = write!(call_args, "{} {}", cc.ty.ir_name(), cc.repr);
                }
                let c = self.coerce(arg, dc.param_tys[0]);
                if !call_args.is_empty() {
                    call_args.push_str(", ");
                }
                let _ = write!(call_args, "{} {}", c.ty.ir_name(), c.repr);
                let out = self.fw.fresh_reg("lcb");
                self.fw.emit(&format!(
                    "{out} = call {} @{}({call_args})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                self.coerce(LlvmVal::new(dc.ret_ty, out), ret_ty)
            }
            LoopCallback::DirectFn {
                llvm_name,
                param_ty,
                ret_ty: fn_ret,
            } => {
                let c = self.coerce(arg, *param_ty);
                let out = self.fw.fresh_reg("lcb");
                self.fw.emit(&format!(
                    "{out} = call {} @{llvm_name}({} {})",
                    fn_ret.ir_name(),
                    c.ty.ir_name(),
                    c.repr
                ));
                self.coerce(LlvmVal::new(*fn_ret, out), ret_ty)
            }
            LoopCallback::Closure { val, .. } => {
                let res = lower_closure_call(self, val, &[arg], ret_ty);
                self.emit_wasm_err_check(true);
                res
            }
        }
    }

    pub(super) fn load_elem_hoisted(
        &mut self,
        hoisted_data: &str,
        idx: &LlvmVal,
        storage_ty: LlvmType,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) -> LlvmVal {
        let raw = emit_raw_data_load(self, hoisted_data, idx, storage_ty, elem_size);
        if elem_kind == 1 || elem_kind == 2 {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
        }
        if raw.ty == elem_ty {
            raw
        } else if raw.ty == LlvmType::Ptr && elem_ty != LlvmType::Ptr {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw,
                elem_ty,
                true,
            )
        } else {
            self.coerce(raw, elem_ty)
        }
    }

    pub(super) fn store_elem_hoisted(
        &mut self,
        hoisted_data: &str,
        idx: &LlvmVal,
        val: LlvmVal,
        storage_ty: LlvmType,
        elem_size: u32,
    ) {
        let coerced = self.coerce(val, storage_ty);
        emit_raw_data_store(self, hoisted_data, idx, &coerced, elem_size);
    }

    pub(super) fn finish_unary_callback(&mut self, cb: LoopCallback) {
        if let LoopCallback::Closure { val, release: true } = cb {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
        }
    }

    pub(super) fn load_elem_unboxed(
        &mut self,
        arr: &LlvmVal,
        idx: &LlvmVal,
        storage_ty: LlvmType,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) -> LlvmVal {
        let raw = emit_array_element_load(self, arr, idx, storage_ty, elem_size, elem_kind);
        if raw.ty == elem_ty {
            raw
        } else if raw.ty == LlvmType::Ptr && elem_ty != LlvmType::Ptr {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw,
                elem_ty,
                true,
            )
        } else {
            self.coerce(raw, elem_ty)
        }
    }

    pub(super) fn store_elem_boxed(
        &mut self,
        arr: &LlvmVal,
        idx: &LlvmVal,
        val: LlvmVal,
        storage_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) {
        let stored = if elem_kind == 1 && val.ty != LlvmType::Ptr {
            emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val)
        } else {
            self.coerce(val, storage_ty)
        };
        emit_array_element_store(self, arr, idx, stored, storage_ty, elem_size, elem_kind);
    }

    /// Compares two same-length literal lists `[a0, ...] == [b0, ...]` directly
    /// element-by-element without heap `flick_array_new` allocations.
    pub(super) fn try_lower_literal_list_eq(
        &mut self,
        la: &[SpecExpr],
        rb: &[SpecExpr],
        negate: bool,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if la.len() != rb.len() || la.is_empty() || la.len() > 8 {
            return Ok(None);
        }
        let n = la.len();
        let mut lvals = Vec::with_capacity(n);
        let mut rvals = Vec::with_capacity(n);
        for i in 0..n {
            let mut lv = live_after.clone();
            for e in &la[i + 1..] {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            for e in rb {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            lvals.push(self.lower_expr_live(&la[i], &lv)?);
        }
        for i in 0..n {
            let mut lv = live_after.clone();
            for e in &rb[i + 1..] {
                collect_used_locals(e, &self.direct_closures, &mut lv);
            }
            rvals.push(self.lower_expr_live(&rb[i], &lv)?);
        }
        let mut all_eq = LlvmVal::new(LlvmType::I1, "true");
        for (l, mut r) in lvals.into_iter().zip(rvals) {
            if r.ty != l.ty {
                r = self.coerce(r, l.ty);
            }
            let eq = match l.ty {
                LlvmType::Agg(_) => super::unboxed::emit_unboxed_eq(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &l,
                    &r,
                    false,
                ),
                LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 | LlvmType::I64 => {
                    let reg = self.fw.fresh_reg("lle.i");
                    self.fw.emit(&format!(
                        "{reg} = icmp eq {} {}, {}",
                        l.ty.ir_name(),
                        l.repr,
                        r.repr
                    ));
                    LlvmVal::new(LlvmType::I1, reg)
                }
                LlvmType::F32 | LlvmType::F64 => {
                    let reg = self.fw.fresh_reg("lle.f");
                    self.fw.emit(&format!(
                        "{reg} = fcmp oeq {} {}, {}",
                        l.ty.ir_name(),
                        l.repr,
                        r.repr
                    ));
                    LlvmVal::new(LlvmType::I1, reg)
                }
                LlvmType::Ptr => self.rt.emit_utf16_eq(self.mw, &mut self.fw, &l, &r, false),
            };
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
            let comb = self.fw.fresh_reg("lle.and");
            self.fw
                .emit(&format!("{comb} = and i1 {}, {}", all_eq.repr, eq.repr));
            all_eq = LlvmVal::new(LlvmType::I1, comb);
        }
        if negate {
            let neg = self.fw.fresh_reg("lle.not");
            self.fw
                .emit(&format!("{neg} = xor i1 {}, true", all_eq.repr));
            return Ok(Some(LlvmVal::new(LlvmType::I1, neg)));
        }
        Ok(Some(all_eq))
    }
}
