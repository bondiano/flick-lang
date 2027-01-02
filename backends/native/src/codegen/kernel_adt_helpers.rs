//! Shared `Option`/`Result`/tuple construction and foreign binding lookup
//! helpers for `flick/native` kernel lowering.

use flick_ir::TypeRef;

use super::collections::{emit_array_element_load, emit_array_element_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{
    emit_box_value, emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag,
    emit_unbox_value,
};

impl FnLower<'_> {
    /// Resolves `(foreign_module, foreign_export)` for a `CallForeign` target via `ProgramIndex`.
    pub(super) fn lookup_foreign_binding(
        &self,
        module: &str,
        name: &str,
    ) -> Option<(String, String)> {
        if module.starts_with("flick:") {
            return Some((module.to_owned(), name.to_owned()));
        }
        self.catalog
            .index
            .lookup_foreign_binding(module, name)
            .map(|(fm, fn_name)| (fm.to_owned(), fn_name.to_owned()))
    }

    pub(super) fn emit_option_some(&mut self, val: LlvmVal, ret_ty: Option<&TypeRef>) -> LlvmVal {
        let some_tag = self.option_ctor_tag("Some").unwrap_or(0);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let layout = self.catalog.get(agg_id).clone();
            let field_ty = layout.fields.last().copied().unwrap_or(val.ty);
            let coerced = self.coerce(val, field_ty);
            return emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                some_tag,
                &[coerced],
            );
        }
        let coerced = self.coerce(val, LlvmType::Ptr);
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            some_tag,
            &[coerced],
        )
    }

    pub(super) fn emit_option_none(&mut self, ret_ty: Option<&TypeRef>) -> LlvmVal {
        let none_tag = self.option_ctor_tag("None").unwrap_or(1);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, none_tag, &[]);
        }
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, none_tag, &[])
    }

    pub(super) fn option_ctor_tag_pub(&self, ctor_name: &str) -> Option<u32> {
        self.option_ctor_tag(ctor_name)
    }

    fn option_ctor_tag(&self, ctor_name: &str) -> Option<u32> {
        self.registry
            .tag_for_name(&["Prelude", "Core", "Option"], ctor_name)
    }

    pub(super) fn result_ctor_tag(&self, ctor_name: &str) -> Option<u32> {
        self.registry
            .tag_for_name(&["Prelude", "Core", "Result"], ctor_name)
    }

    pub(super) fn emit_result_ctor(
        &mut self,
        ctor_name: &str,
        fallback_tag: u32,
        val: LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let tag = self.result_ctor_tag(ctor_name).unwrap_or(fallback_tag);
        if let Some(t) = ret_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let layout = self.catalog.get(agg_id).clone();
            let field_ty = match &layout.kind {
                super::unboxed::AggKind::TaggedPacked { ctor_fields } => ctor_fields
                    .get(&tag)
                    .and_then(|fs| fs.first())
                    .copied()
                    .unwrap_or(val.ty),
                _ => layout.fields.last().copied().unwrap_or(val.ty),
            };
            let coerced = self.coerce(val, field_ty);
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &[coerced]);
        }
        let coerced = self.coerce(val, LlvmType::Ptr);
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            tag,
            &[coerced],
        )
    }

    pub(super) fn emit_pair(
        &mut self,
        a: LlvmVal,
        b: LlvmVal,
        pair_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if let Some(t) = pair_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let ca = self.coerce(a, expected.first().copied().unwrap_or(LlvmType::Ptr));
            let cb = self.coerce(b, expected.get(1).copied().unwrap_or(LlvmType::Ptr));
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[ca, cb]);
        }
        let ca = self.coerce(a, LlvmType::Ptr);
        let cb = self.coerce(b, LlvmType::Ptr);
        self.rt
            .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[ca, cb])
    }

    pub(super) fn emit_triple(
        &mut self,
        a: LlvmVal,
        b: LlvmVal,
        c: LlvmVal,
        triple_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if let Some(t) = triple_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let ca = self.coerce(a, expected.first().copied().unwrap_or(LlvmType::Ptr));
            let cb = self.coerce(b, expected.get(1).copied().unwrap_or(LlvmType::Ptr));
            let cc = self.coerce(c, expected.get(2).copied().unwrap_or(LlvmType::Ptr));
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[ca, cb, cc]);
        }
        let ca = self.coerce(a, LlvmType::Ptr);
        let cb = self.coerce(b, LlvmType::Ptr);
        let cc = self.coerce(c, LlvmType::Ptr);
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            0,
            &[ca, cb, cc],
        )
    }

    pub(super) fn emit_cond_option(
        &mut self,
        cond_reg: &str,
        option_ty: Option<&TypeRef>,
        build_some: impl FnOnce(&mut Self) -> LlvmVal,
    ) -> LlvmVal {
        let lbl_some = self.fw.fresh_label("opt.some");
        let lbl_none = self.fw.fresh_label("opt.none");
        let lbl_join = self.fw.fresh_label("opt.join");
        self.fw.emit_term(&format!(
            "br i1 {cond_reg}, label %{lbl_some}, label %{lbl_none}"
        ));
        let out_llvm = option_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });

        self.fw.start_block(&lbl_some);
        let payload = build_some(self);
        let some_v = self.emit_option_some(payload, option_ty);
        let some_c = self.coerce(some_v, out_llvm);
        let some_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_none);
        let none_v = self.emit_option_none(option_ty);
        let none_c = self.coerce(none_v, out_llvm);
        let none_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("opt.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{some_blk} ], [ {}, %{none_blk} ]",
            out_llvm.ir_name(),
            some_c.repr,
            none_c.repr
        ));
        LlvmVal::new(out_llvm, out)
    }

    /// Lowers `SpecExprKind::Unwrap` (`Option?`): early-returns `None` from the
    /// enclosing `Option`-returning function on `None`, or unwraps `Some x`.
    pub(super) fn lower_option_unwrap(&mut self, opt_val: &LlvmVal, ret_ty: LlvmType) -> LlvmVal {
        let none_tag = self.registry.lookup("Prelude", "None").map_or(0, |c| c.tag);
        let some_tag = self.registry.lookup("Prelude", "Some").map_or(1, |c| c.tag);
        let is_some = if let LlvmType::Agg(agg_id) = opt_val.ty {
            emit_test_unboxed_tag(self.catalog, &mut self.fw, opt_val, agg_id, some_tag)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, opt_val);
            let cmp = self.fw.fresh_reg("uw.issome");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {}, {some_tag}", tag.repr));
            LlvmVal::new(LlvmType::I1, cmp)
        };
        let lbl_none = self.fw.fresh_label("uw.none");
        let lbl_some = self.fw.fresh_label("uw.some");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_some}, label %{lbl_none}",
            is_some.repr
        ));

        let saved_owned = self.owned.clone();
        self.fw.start_block(&lbl_none);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opt_val);
        if let Some(tok) = self.pending_reuse.clone() {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tok);
        }
        let temps = self.wasm_err_temps.clone();
        for t in temps.iter().rev() {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, t);
        }
        self.release_all_owned_and_vars();
        self.emit_destroy_all_arenas();
        for _ in 0..self.local_region_depth {
            self.rt.require_array(self.mw);
            self.fw.emit("call void @flick_local_region_exit()");
        }
        let none_ret = match self.fn_ret_ty {
            LlvmType::Agg(ret_agg) => {
                emit_construct_unboxed(self.catalog, &mut self.fw, ret_agg, none_tag, &[])
            }
            LlvmType::Ptr => self.emit_static_nullary_adt(none_tag),
            other => LlvmVal::new(other, other.zero_lit()),
        };
        self.fw.emit_ret(self.fn_ret_ty, &none_ret.repr);

        self.owned = saved_owned;
        self.fw.start_block(&lbl_some);
        let some_val = if let LlvmType::Agg(agg_id) = opt_val.ty {
            let v = emit_extract_unboxed_field(
                self.catalog,
                &mut self.fw,
                opt_val,
                agg_id,
                some_tag,
                0,
            );
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            v
        } else {
            let raw = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                opt_val,
                &[LlvmType::Ptr],
                0,
            );
            if ret_ty == LlvmType::Ptr {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                raw
            } else {
                emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &raw,
                    ret_ty,
                    false,
                )
            }
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opt_val);
        self.coerce(some_val, ret_ty)
    }

    pub(super) fn emit_defect_or_assert(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if self.rt.profile.supports_posix_host {
            self.rt.require_posix(self.mw);
            if fname == "flickAssert" && evaled.len() == 2 {
                self.mw.declare_extern(
                    "flick_debug_assert_fail",
                    "declare void @flick_debug_assert_fail(ptr nocapture readonly, ptr nocapture readonly) noreturn",
                );
                let val_ptr = if evaled[1].ty == LlvmType::Ptr {
                    evaled[1].clone()
                } else {
                    emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1])
                };
                self.fw.emit(&format!(
                    "call void @flick_debug_assert_fail(ptr {}, ptr {})",
                    evaled[0].repr, val_ptr.repr
                ));
            } else if fname == "flickTodo" {
                self.mw.declare_extern(
                    "flick_defect_todo",
                    "declare void @flick_defect_todo(ptr nocapture readonly) noreturn",
                );
                self.fw.emit(&format!(
                    "call void @flick_defect_todo(ptr {})",
                    evaled[0].repr
                ));
            } else {
                self.fw.emit(&format!(
                    "call void @flick_defect_utf16(ptr {})",
                    evaled[0].repr
                ));
            }
        } else {
            if evaled.len() == 2 {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
            self.emit_destroy_all_arenas();
            self.rt.require_trap(self.mw);
            self.fw.emit("call void @llvm.trap()");
        }
        self.fw.emit_term("unreachable");
        let rty = ret_ty.map_or(LlvmType::I32, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        LlvmVal::new(rty, rty.zero_lit())
    }

    pub(super) fn emit_array_elem_kind(&mut self, arr: &str) -> String {
        let p = self.fw.fresh_reg("aekp");
        let v = self.fw.fresh_reg("aek");
        self.fw.emit(&format!(
            "{p} = getelementptr inbounds {{ %flick_header, i32, i32, i32, i32, ptr }}, ptr {arr}, i32 0, i32 3"
        ));
        self.fw.emit(&format!("{v} = load i32, ptr {p}, align 4"));
        v
    }

    pub(super) fn emit_array_data(&mut self, arr: &str) -> String {
        let p = self.fw.fresh_reg("adatap");
        let v = self.fw.fresh_reg("adata");
        self.fw.emit(&format!(
            "{p} = getelementptr inbounds {{ %flick_header, i32, i32, i32, i32, ptr }}, ptr {arr}, i32 0, i32 5"
        ));
        self.fw.emit(&format!("{v} = load ptr, ptr {p}"));
        v
    }

    pub(super) fn emit_owned_backing_ptr(&mut self, oa: &str) -> String {
        let p = self.fw.fresh_reg("oabp");
        let v = self.fw.fresh_reg("oab");
        self.fw.emit(&format!(
            "{p} = getelementptr inbounds {{ %flick_header, ptr, i32, i32 }}, ptr {oa}, i32 0, i32 1"
        ));
        self.fw.emit(&format!("{v} = load ptr, ptr {p}"));
        v
    }

    pub(super) fn emit_owned_start_i32(&mut self, oa: &str) -> String {
        let p = self.fw.fresh_reg("oasp");
        let v = self.fw.fresh_reg("oas");
        self.fw.emit(&format!(
            "{p} = getelementptr inbounds {{ %flick_header, ptr, i32, i32 }}, ptr {oa}, i32 0, i32 2"
        ));
        self.fw.emit(&format!("{v} = load i32, ptr {p}, align 4"));
        v
    }

    pub(super) fn emit_owned_len_i32(&mut self, oa: &str) -> String {
        let st = self.emit_owned_start_i32(oa);
        let ep = self.fw.fresh_reg("oaep");
        let en = self.fw.fresh_reg("oae");
        let lt = self.fw.fresh_reg("oalt");
        let diff = self.fw.fresh_reg("oadiff");
        let len = self.fw.fresh_reg("oalen");
        self.fw.emit(&format!(
            "{ep} = getelementptr inbounds {{ %flick_header, ptr, i32, i32 }}, ptr {oa}, i32 0, i32 3"
        ));
        self.fw.emit(&format!("{en} = load i32, ptr {ep}, align 4"));
        self.fw.emit(&format!("{lt} = icmp ult i32 {en}, {st}"));
        self.fw.emit(&format!("{diff} = sub i32 {en}, {st}"));
        self.fw
            .emit(&format!("{len} = select i1 {lt}, i32 0, i32 {diff}"));
        len
    }

    pub(super) fn emit_owned_elem_load(
        &mut self,
        oa: &LlvmVal,
        idx: &LlvmVal,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) -> LlvmVal {
        let bak = self.emit_owned_backing_ptr(&oa.repr);
        let st = self.emit_owned_start_i32(&oa.repr);
        let idx_i32 = self.coerce(idx.clone(), LlvmType::I32);
        let abs = self.fw.fresh_reg("oag.abs");
        self.fw
            .emit(&format!("{abs} = add i32 {st}, {}", idx_i32.repr));
        emit_array_element_load(
            self,
            &LlvmVal::new(LlvmType::Ptr, bak),
            &LlvmVal::new(LlvmType::I32, abs),
            elem_ty,
            elem_size,
            elem_kind,
        )
    }

    pub(super) fn emit_owned_elem_store(
        &mut self,
        oa: &LlvmVal,
        idx: &LlvmVal,
        val: LlvmVal,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) {
        let bak = self.emit_owned_backing_ptr(&oa.repr);
        let st = self.emit_owned_start_i32(&oa.repr);
        let idx_i32 = self.coerce(idx.clone(), LlvmType::I32);
        let abs = self.fw.fresh_reg("oas.abs");
        self.fw
            .emit(&format!("{abs} = add i32 {st}, {}", idx_i32.repr));
        emit_array_element_store(
            self,
            &LlvmVal::new(LlvmType::Ptr, bak),
            &LlvmVal::new(LlvmType::I32, abs),
            val,
            elem_ty,
            elem_size,
            elem_kind,
        );
    }
}
