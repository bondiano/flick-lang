//! Value, list, and unary callback boxing adapters for `Gen.*` and `Test.*`.

use std::{mem, slice};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{IrType, TypeRef};

use super::closure::emit_curried_closure_call_in_fw;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_load};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;
use super::unboxed::emit_box_value;
use super::unboxed_util::normalize_type_app;

impl FnLower<'_> {
    pub(super) fn is_unboxed_elem_list(&mut self, ty: &TypeRef) -> bool {
        let norm = normalize_type_app(ty);
        if super::adt_eq::is_list_type(self.program, Some(&norm))
            && let Some(elem_ref) = collection_item_type(Some(&norm))
        {
            let (_, _, ek) = collection_elem_layout(
                self.program,
                self.catalog,
                Some(elem_ref),
                self.rt.profile.pointer_bits,
            );
            return ek != 1 || self.type_needs_boundary_adapt(elem_ref, 0);
        }
        false
    }

    /// Converts a typed/packed list into a uniform `FLICK_ELEM_PTR` list of boxed elements.
    pub(super) fn emit_box_list_to_ptrs(&mut self, arr: LlvmVal, elem_ref: &TypeRef) -> LlvmVal {
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            Some(elem_ref),
            self.rt.profile.pointer_bits,
        );
        if elem_kind == 1 && !self.type_needs_boundary_adapt(elem_ref, 0) {
            return arr;
        }
        self.rt.require_array(self.mw);
        let ek = self.fw.fresh_reg("bl.ek");
        let is_boxed = self.fw.fresh_reg("bl.isb");
        self.fw.emit(&format!(
            "{ek} = call i32 @flick_array_elem_kind(ptr {})",
            arr.repr
        ));
        self.fw.emit(&format!("{is_boxed} = icmp eq i32 {ek}, 1"));
        let l_keep = self.fw.fresh_label("bl.keep");
        let l_conv = self.fw.fresh_label("bl.conv");
        let l_done = self.fw.fresh_label("bl.done");
        self.fw.emit_term(&format!(
            "br i1 {is_boxed}, label %{l_keep}, label %{l_conv}"
        ));

        self.fw.start_block(&l_keep);
        self.fw.emit_term(&format!("br label %{l_done}"));

        self.fw.start_block(&l_conv);
        let len = self.fw.fresh_reg("bl.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            arr.repr
        ));
        let ptr_sz = u32::from(self.rt.profile.pointer_bits / 8);
        let out_reg = self.fw.fresh_reg("bl.out");
        self.fw.emit(&format!(
            "{out_reg} = call ptr @flick_array_new(i32 {len}, i32 {len}, i32 {ptr_sz}, i32 1, i16 {TAG_LIST})"
        ));
        let out_val = LlvmVal::new(LlvmType::Ptr, out_reg);
        let ip = self.fw.fresh_reg("bl.ip");
        self.fw.emit_alloca(&ip, "i32");
        self.fw.emit(&format!("store i32 0, ptr {ip}"));
        let l_c = self.fw.fresh_label("bl.c");
        let l_b = self.fw.fresh_label("bl.b");
        let l_e = self.fw.fresh_label("bl.e");
        self.fw.emit_term(&format!("br label %{l_c}"));

        self.fw.start_block(&l_c);
        let idx = self.fw.fresh_reg("bl.i");
        let lt = self.fw.fresh_reg("bl.lt");
        self.fw.emit(&format!("{idx} = load i32, ptr {ip}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {idx}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_b}, label %{l_e}"));

        self.fw.start_block(&l_b);
        let raw_el = emit_array_element_load(
            self,
            &arr,
            &LlvmVal::new(LlvmType::I32, idx.clone()),
            elem_ty,
            elem_size,
            elem_kind,
        );
        let boxed_el = self.emit_box_test_val(raw_el, Some(elem_ref));
        self.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {}, i32 {idx}, ptr {})",
            out_val.repr, boxed_el.repr
        ));
        let ni = self.fw.fresh_reg("bl.ni");
        self.fw.emit(&format!("{ni} = add i32 {idx}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {ip}"));
        self.fw.emit_term(&format!("br label %{l_c}"));

        self.fw.start_block(&l_e);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arr);
        let conv_end = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_done}"));

        self.fw.start_block(&l_done);
        let res = self.fw.fresh_reg("bl.res");
        self.fw.emit(&format!(
            "{res} = phi ptr [ {}, %{l_keep} ], [ {}, %{conv_end} ]",
            arr.repr, out_val.repr
        ));
        LlvmVal::new(LlvmType::Ptr, res)
    }

    pub(super) fn emit_box_test_val(&mut self, val: LlvmVal, ty: Option<&TypeRef>) -> LlvmVal {
        if let Some(t) = ty {
            let norm = normalize_type_app(t);
            if val.ty == LlvmType::Ptr
                && super::adt_eq::is_list_type(self.program, Some(&norm))
                && let Some(elem_ref) = collection_item_type(Some(&norm)).cloned()
            {
                return self.emit_box_list_to_ptrs(val, &elem_ref);
            }
            return self.emit_box_boundary_field(val, t);
        }
        if val.ty == LlvmType::Ptr {
            val
        } else {
            emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val)
        }
    }

    /// Adapts a unary callback (`Unit -> Assertion`, `a -> Assertion`, `a -> b`)
    /// to uniform boxed ABI `ptr (ptr %cl.env, ptr %p.0)`.
    pub(super) fn emit_box_test_unary_cb(&mut self, cl: &LlvmVal, raw: &SpecExpr) -> LlvmVal {
        if self.is_fallback_abi() {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        }
        let already_boxed = match &raw.kind {
            SpecExprKind::CallFallback { .. } => true,
            SpecExprKind::Local(n) => {
                self.boxed_params.contains(n) && !self.local_lambda_abis.contains_key(n)
            }
            _ => false,
        };
        if already_boxed {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        }
        let Some(ty) = raw.ty.as_ref() else {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        };
        let mut cur = ty.clone();
        while let IrType::Forall { body, .. } = &*cur {
            cur = body.clone();
        }
        let IrType::Fun { param, result, .. } = &*cur else {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        };
        let p_ty = self.catalog.resolve_type(self.program, param);
        let r_ty = self.catalog.resolve_type(self.program, result);
        let needs = p_ty != LlvmType::Ptr
            || r_ty != LlvmType::Ptr
            || self.type_needs_boundary_adapt(param, 0)
            || self.type_needs_boundary_adapt(result, 0)
            || self.is_unboxed_elem_list(param)
            || self.is_unboxed_elem_list(result);
        if !needs {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        }
        let sym = self.fresh_tramp_name("test_cb", "<test:cb>");
        let saved_fw = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let inner = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &env,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let raw_p = LlvmVal::new(LlvmType::Ptr, "%p.0");
        let unb_p = self.emit_unbox_boundary_field(raw_p, param);
        let arg = self.coerce(unb_p, p_ty);
        let raw_ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &inner,
            &[arg],
            r_ty,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let boxed_ret = self.emit_box_test_val(raw_ret, Some(result));
        self.fw.emit_term(&format!("ret ptr {}", boxed_ret.repr));
        let body_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl.env, ptr %p.0) {{\n{body_buf}}}",
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        let cl_ptr = self.coerce(cl.clone(), LlvmType::Ptr);
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            slice::from_ref(&cl_ptr),
        )
    }
}
