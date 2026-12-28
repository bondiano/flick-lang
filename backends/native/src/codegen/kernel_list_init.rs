//! Zero-closure-allocation direct-call lowering for `List.initialize`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::closure::lower_direct_lambda;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_store};
use super::escape::DirectClosure;
use super::expr::{FnLower, format_call_args};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

enum DirectInitCallee {
    DirectLambda(DirectClosure),
    TopLevel {
        llvm_name: String,
        param_ty: LlvmType,
        ret_ty: LlvmType,
    },
}

impl FnLower<'_> {
    /// Direct-call fast path for `List.initialize n f` when `f` is a 1-arg lambda
    /// or direct top-level 1-arg function, avoiding closure allocation and indirect calls.
    #[expect(
        clippy::too_many_lines,
        reason = "emits direct-call array initialization loop without closure heap allocation"
    )]
    pub(super) fn try_lower_direct_list_initialize(
        &mut self,
        n_expr: &SpecExpr,
        cb_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let callee = match &cb_expr.kind {
            SpecExprKind::Lambda { params, body } if params.len() == 1 => {
                let dc = lower_direct_lambda(self, params, body, cb_expr)?;
                if dc.param_tys.len() != 1 {
                    return Ok(None);
                }
                DirectInitCallee::DirectLambda(dc)
            }
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(sig) = self.sigs.get(target) else {
                    return Ok(None);
                };
                if sig.params.len() != 1 {
                    return Ok(None);
                }
                DirectInitCallee::TopLevel {
                    llvm_name: sig.llvm_name.clone(),
                    param_ty: sig.params[0].1,
                    ret_ty: sig.ret,
                }
            }
            _ => return Ok(None),
        };

        let mut n_live = live_after.clone();
        collect_used_locals(cb_expr, &self.direct_closures, &mut n_live);
        let n_raw = self.lower_expr_live(n_expr, &n_live)?;

        self.rt.require_array(self.mw);
        let elem_ref = collection_item_type(whole.ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let neg = self.fw.fresh_reg("lineg");
        let clen = self.fw.fresh_reg("lilen");
        self.fw
            .emit(&format!("{neg} = icmp slt i32 {}, 0", n_raw.repr));
        self.fw.emit(&format!(
            "{clen} = select i1 {neg}, i32 0, i32 {}",
            n_raw.repr
        ));
        let arr = self.fw.fresh_reg("liarr");
        self.fw.emit(&format!(
            "{arr} = call ptr @flick_array_new(i32 {clen}, i32 {clen}, i32 {elem_size}, i32 {elem_kind}, i16 {TAG_LIST})"
        ));
        let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
        let idx_slot = self.fw.fresh_reg("li.i");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let lbl_c = self.fw.fresh_label("li.cond");
        let lbl_b = self.fw.fresh_label("li.body");
        let lbl_d = self.fw.fresh_label("li.done");
        self.fw.emit_term(&format!("br label %{lbl_c}"));
        self.fw.start_block(&lbl_c);
        let i_reg = self.fw.fresh_reg("li.idx");
        self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
        let cmp = self.fw.fresh_reg("li.cmp");
        self.fw
            .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {clen}"));
        self.fw
            .emit_term(&format!("br i1 {cmp}, label %{lbl_b}, label %{lbl_d}"));
        self.fw.start_block(&lbl_b);
        let idx_val = LlvmVal::new(LlvmType::I32, i_reg.clone());
        let raw_item = match &callee {
            DirectInitCallee::DirectLambda(dc) => {
                let mut call_vals = Vec::with_capacity(dc.captures.len() + 1);
                for (cap_name, cap_ty) in &dc.captures {
                    let v = self.locals.get(cap_name).cloned().ok_or_else(|| {
                        CodegenError::at(whole.span, format!("unresolved capture `{cap_name}`"))
                    })?;
                    let coerced = self.coerce(v, *cap_ty);
                    if self.catalog.is_managed(coerced.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &coerced);
                    }
                    call_vals.push(coerced);
                }
                call_vals.push(self.coerce(idx_val.clone(), dc.param_tys[0]));
                let args_str = format_call_args(&call_vals);
                let res = self.fw.fresh_reg("lid");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                LlvmVal::new(dc.ret_ty, res)
            }
            DirectInitCallee::TopLevel {
                llvm_name,
                param_ty,
                ret_ty,
            } => {
                let arg = self.coerce(idx_val.clone(), *param_ty);
                let args_str = format_call_args(&[arg]);
                let res = self.fw.fresh_reg("lid");
                self.fw.emit(&format!(
                    "{res} = call {} @{llvm_name}({args_str})",
                    ret_ty.ir_name()
                ));
                LlvmVal::new(*ret_ty, res)
            }
        };
        let item = self.coerce(raw_item, elem_ty);
        emit_array_element_store(
            self, &arr_val, &idx_val, item, elem_ty, elem_size, elem_kind,
        );
        let nxt = self.fw.fresh_reg("li.nxt");
        self.fw.emit(&format!("{nxt} = add nuw i32 {i_reg}, 1"));
        self.fw.emit(&format!("store i32 {nxt}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_c}"));
        self.fw.start_block(&lbl_d);
        if let DirectInitCallee::DirectLambda(dc) = &callee {
            for (cap_name, _) in &dc.captures {
                if !live_after.contains(cap_name)
                    && !self.is_protected_outer(cap_name)
                    && let Some(val) = self.owned.remove(cap_name)
                {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                }
            }
        }
        Ok(Some(arr_val))
    }
}
