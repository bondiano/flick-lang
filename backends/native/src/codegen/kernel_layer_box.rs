//! Service implementation record and closure boxing adapters for `Layer.*`.

use std::{mem, slice};

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef, cmp_utf16};

use super::closure::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;
use super::unboxed_box::{emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    /// Converts a service implementation record into a `FLICK_TAG_DICT` whose method
    /// closures all expose the uniform boxed-curried ABI (`Ptr -> ... -> Ptr`).
    pub(super) fn emit_box_service_impl(&mut self, val: &LlvmVal, ty: Option<&TypeRef>) -> LlvmVal {
        let mut fw = mem::take(&mut self.fw);
        let out = self.emit_box_service_impl_in_fw(&mut fw, val, ty);
        self.fw = fw;
        out
    }

    fn emit_box_service_impl_in_fw(
        &mut self,
        fw: &mut FuncWriter,
        val: &LlvmVal,
        ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let Some(fields) = ty.and_then(|t| self.resolve_service_record_fields(t)) else {
            return emit_box_value(self.catalog, self.mw, self.rt, fw, val);
        };
        self.rt.require_dict(self.mw);
        let dreg = fw.fresh_reg("svcd");
        fw.emit(&format!(
            "{dreg} = call ptr @flick_dict_new(i32 {})",
            fields.len()
        ));
        for (idx, (label, fty)) in fields.iter().enumerate() {
            let raw_field = match val.ty {
                LlvmType::Agg(agg_id) => {
                    let extracted =
                        emit_extract_unboxed_field(self.catalog, fw, val, agg_id, 0, idx);
                    if self.catalog.is_managed(extracted.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, fw, &extracted);
                    }
                    extracted
                }
                LlvmType::Ptr => {
                    let mut bytes = label.as_bytes().to_vec();
                    bytes.push(0);
                    let kptr = self.mw.intern_utf8(&bytes).0;
                    let got = fw.fresh_reg("svcf");
                    fw.emit(&format!(
                        "{got} = call ptr @flick_record_get_ptr(ptr {}, ptr {kptr}, i32 {idx})",
                        val.repr
                    ));
                    LlvmVal::new(LlvmType::Ptr, got)
                }
                _ => emit_box_value(self.catalog, self.mw, self.rt, fw, val),
            };
            let boxed_field = if raw_field.ty == LlvmType::Ptr && is_fun_or_forall_ty(fty) {
                self.emit_box_service_method_in_fw(fw, &raw_field, fty)
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, fw, &raw_field)
            };
            let mut bytes = label.as_bytes().to_vec();
            bytes.push(0);
            let kptr = self.mw.intern_utf8(&bytes).0;
            fw.emit(&format!(
                "call void @flick_dict_set(ptr {dreg}, ptr {kptr}, ptr {})",
                boxed_field.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, fw, &boxed_field);
        }
        emit_release_val(self.catalog, self.mw, self.rt, fw, val);
        LlvmVal::new(LlvmType::Ptr, dreg)
    }

    fn resolve_service_record_fields(&self, ty: &TypeRef) -> Option<Vec<(String, TypeRef)>> {
        let mut cur = ty.clone();
        for _ in 0..8 {
            match &*cur {
                IrType::Forall { body, .. } => cur = body.clone(),
                IrType::Record { fields, tail: None } => {
                    let mut sorted = fields.clone();
                    sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                    return Some(sorted);
                }
                IrType::Named { module, name, .. } => {
                    let decl = self
                        .catalog
                        .index
                        .find_type_decl(self.program, module, name)
                        .and_then(|td| td.alias.as_ref())?;
                    cur = decl.clone();
                }
                _ => return None,
            }
        }
        None
    }

    pub(super) fn emit_record_or_service_dict(
        &mut self,
        evaled: Vec<(String, LlvmVal, Option<TypeRef>)>,
        whole_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let is_svc_impl = whole_ty.is_some_and(|t| match &**t {
            IrType::Named { module, name, .. } => {
                super::types::lang_of(self.program, module, name)
                    == Some(flick_ir::Lang::ServiceImpl)
            }
            _ => false,
        });
        let pairs: Vec<(String, LlvmVal)> = evaled
            .into_iter()
            .map(|(l, v, fty)| {
                if is_svc_impl
                    && v.ty == LlvmType::Ptr
                    && let Some(t) = fty.as_ref()
                    && is_fun_or_forall_ty(t)
                {
                    (l, self.emit_box_service_method(&v, t))
                } else {
                    (l, v)
                }
            })
            .collect();
        self.emit_record_dict(&pairs)
    }

    pub(super) fn emit_box_service_method(&mut self, cl: &LlvmVal, ty: &TypeRef) -> LlvmVal {
        let mut fw = mem::take(&mut self.fw);
        let out = self.emit_box_service_method_in_fw(&mut fw, cl, ty);
        self.fw = fw;
        out
    }

    fn emit_box_service_method_in_fw(
        &mut self,
        fw: &mut FuncWriter,
        cl: &LlvmVal,
        ty: &TypeRef,
    ) -> LlvmVal {
        let (param_tys, param_refs, ret_ty, ret_ref) = self.flatten_service_method_abi(ty);
        if param_tys.is_empty()
            || (param_tys.iter().all(|&p| p == LlvmType::Ptr)
                && ret_ty == LlvmType::Ptr
                && param_refs.iter().all(|r| {
                    r.as_ref()
                        .is_none_or(|t| !self.type_needs_boundary_adapt(t, 0))
                })
                && !self.type_needs_boundary_adapt(&ret_ref, 0))
        {
            return cl.clone();
        }
        let cache_key = super::unboxed_util::full_type_key(ty);
        let sym = if let Some(cached) = self.mw.svc_box_cache.get(&cache_key) {
            cached.clone()
        } else {
            let emitted =
                self.emit_curried_box_adapter_fn(&param_tys, &param_refs, ret_ty, &ret_ref, 0);
            self.mw.svc_box_cache.insert(cache_key, emitted.clone());
            emitted
        };
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        self.rt
            .emit_closure_heap_aggregate(self.mw, fw, self.catalog, &entry, slice::from_ref(cl))
    }

    pub(super) fn emit_unbox_boxed_closure_if_needed(
        &mut self,
        val: LlvmVal,
        to_ty: &TypeRef,
    ) -> LlvmVal {
        if val.ty != LlvmType::Ptr || !self.fun_has_non_ptr_abi(to_ty) {
            return val;
        }
        let Some((abi_tag, boxed_sym, spec_sym)) = self.emit_boxed_to_concrete_closure_fn(to_ty)
        else {
            return val;
        };
        let boxed_fn = LlvmVal::new(LlvmType::Ptr, format!("@{boxed_sym}"));
        let spec_fn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
        super::closure_abi::emit_dual_abi_closure(
            self.mw,
            &mut self.fw,
            self.catalog,
            self.rt,
            abi_tag,
            &boxed_fn,
            &spec_fn,
            slice::from_ref(&val),
        )
    }

    pub(super) fn fun_has_non_ptr_abi(&mut self, ty: &TypeRef) -> bool {
        Self::peel_one_fun(ty).is_some() && self.type_needs_boundary_adapt(ty, 0)
    }

    fn emit_boxed_to_concrete_closure_fn(
        &mut self,
        dst: &TypeRef,
    ) -> Option<(u32, String, String)> {
        let cache_key = super::unboxed_util::full_type_key(dst);
        if let Some(cached) = self.mw.unbox_cl_cache.get(&cache_key) {
            return Some(cached.clone());
        }
        let (dp, dr) = Self::peel_one_fun(dst)?;
        let dst_param_ty = self.catalog.resolve_type(self.program, &dp);
        let dst_ret_ty = self.catalog.resolve_type(self.program, &dr);
        let abi_tag =
            super::closure_abi::closure_abi_tag(self.catalog, Some(dst_param_ty), dst_ret_ty);
        let name = self.fresh_tramp_name("unbox_cl", "<unbox:cl>");
        let saved_fw = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let (env_tys, cap_idx): (&[LlvmType], usize) = if abi_tag != 0 {
            (&[LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr], 2)
        } else {
            (&[LlvmType::Ptr, LlvmType::Ptr], 1)
        };
        let inner =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, &env, env_tys, cap_idx);
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let arg = self.emit_box_boundary_field(LlvmVal::new(dst_param_ty, "%p.0"), &dp);
        let raw_ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &inner,
            &[arg],
            LlvmType::Ptr,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let out = self.emit_unbox_boundary_field(raw_ret, &dr);
        let out = self.coerce(out, dst_ret_ty);
        self.fw.emit_ret(dst_ret_ty, &out.repr);
        let body_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal {} @{name}(ptr %cl.env, {} %p.0) {{\n{body_buf}}}",
            dst_ret_ty.ir_name(),
            dst_param_ty.ir_name(),
        ));
        let boxed_sym = if abi_tag != 0 {
            super::closure_abi::emit_boxed_closure_thunk(
                self.catalog,
                self.mw,
                self.rt,
                &name,
                Some(dst_param_ty),
                dst_ret_ty,
            )
        } else {
            name.clone()
        };
        let res = (abi_tag, boxed_sym, name);
        self.mw.unbox_cl_cache.insert(cache_key, res.clone());
        Some(res)
    }

    fn flatten_service_method_abi(
        &mut self,
        ty: &TypeRef,
    ) -> (Vec<LlvmType>, Vec<Option<TypeRef>>, LlvmType, TypeRef) {
        let mut params = Vec::new();
        let mut refs = Vec::new();
        let mut cur = ty.clone();
        loop {
            match &*cur {
                IrType::Forall {
                    constraints, body, ..
                } => {
                    for _ in constraints {
                        params.push(LlvmType::Ptr);
                        refs.push(None);
                    }
                    cur = body.clone();
                }
                IrType::Fun { param, result, .. } => {
                    params.push(self.catalog.resolve_type(self.program, param));
                    refs.push(Some(param.clone()));
                    cur = result.clone();
                }
                _ => break,
            }
        }
        let ret = self.catalog.resolve_type(self.program, &cur);
        (params, refs, ret, cur)
    }

    fn emit_curried_box_adapter_fn(
        &mut self,
        param_tys: &[LlvmType],
        param_refs: &[Option<TypeRef>],
        final_ret: LlvmType,
        final_ret_ref: &TypeRef,
        step: usize,
    ) -> String {
        let is_last = step + 1 >= param_tys.len();
        let nested_sym = (!is_last).then(|| {
            self.emit_curried_box_adapter_fn(
                param_tys,
                param_refs,
                final_ret,
                final_ret_ref,
                step + 1,
            )
        });
        let pty = param_tys[step];
        let call_ret = if is_last { final_ret } else { LlvmType::Ptr };
        let sym = self.fresh_tramp_name("svc_box", "<svc:box>");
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
        let arg = if let Some(pref) = &param_refs[step] {
            let u = self.emit_unbox_boundary_field(raw_p, pref);
            self.coerce(u, pty)
        } else {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw_p,
                pty,
                true,
            )
        };
        let raw_ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &inner,
            &[arg],
            call_ret,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let out = if let Some(nsym) = nested_sym {
            let nent = LlvmVal::new(LlvmType::Ptr, format!("@{nsym}"));
            self.rt.emit_closure_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                &nent,
                slice::from_ref(&raw_ret),
            )
        } else {
            self.emit_box_boundary_field(raw_ret, final_ret_ref)
        };
        self.fw.emit_term(&format!("ret ptr {}", out.repr));
        let body_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl.env, ptr %p.0) {{\n{body_buf}}}",
        ));
        sym
    }

    pub(super) fn emit_adapt_unit_fn_to_boxed(&mut self, cl: &LlvmVal, raw: &SpecExpr) -> LlvmVal {
        let (p_ty, r_ty) = self.resolve_cb_param_ret(raw, LlvmType::I32, LlvmType::Ptr);
        if p_ty == LlvmType::Ptr && r_ty == LlvmType::Ptr {
            return cl.clone();
        }
        let sym = self.fresh_tramp_name("lyr_u1", "<lyr:u1>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let inner = self.rt.emit_load_aggregate_field(
            &mut fw,
            self.catalog,
            &env,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let arg = emit_unbox_value(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%p.0"),
            p_ty,
            true,
        );
        let raw_ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &inner,
            &[arg],
            r_ty,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let out = emit_box_value(self.catalog, self.mw, self.rt, &mut fw, &raw_ret);
        fw.emit_term(&format!("ret ptr {}", out.repr));
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            slice::from_ref(cl),
        )
    }

    pub(super) fn emit_adapt_unary_to_boxed(&mut self, cl: &LlvmVal, raw: &SpecExpr) -> LlvmVal {
        let (p_ty, r_ty) = self.resolve_cb_param_ret(raw, LlvmType::Ptr, LlvmType::Ptr);
        if p_ty == LlvmType::Ptr && r_ty == LlvmType::Ptr {
            return cl.clone();
        }
        self.emit_adapt_unit_fn_to_boxed(cl, raw)
    }

    pub(super) fn emit_wrap_service_factory_unary(
        &mut self,
        cl: &LlvmVal,
        impl_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let r_ty = impl_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let sym = self.fresh_tramp_name("lyr_syf", "<lyr:syf>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let inner = self.rt.emit_load_aggregate_field(
            &mut fw,
            self.catalog,
            &env,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let raw_impl = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &inner,
            &[LlvmVal::unit()],
            r_ty,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &inner);
        let dict = self.emit_box_service_impl_in_fw(&mut fw, &raw_impl, impl_ty);
        fw.emit_term(&format!("ret ptr {}", dict.repr));
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl.env, ptr %p.0) {{\n{fw}}}"
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            slice::from_ref(cl),
        )
    }

    pub(super) fn emit_wrap_service_factory_eff(
        &mut self,
        eff_cl: &LlvmVal,
        impl_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let sym = self.fresh_tramp_name("lyr_eff", "<lyr:eff>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let inner = self.rt.emit_load_aggregate_field(
            &mut fw,
            self.catalog,
            &env,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        let inner_entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &inner, &[LlvmType::Ptr], 0);
        let raw_ptr = fw.fresh_reg("le.raw");
        fw.emit(&format!(
            "{raw_ptr} = call ptr {}(ptr {})",
            inner_entry.repr, inner.repr
        ));
        let r_ty = impl_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let impl_val = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, raw_ptr),
            r_ty,
        );
        let dict = self.emit_box_service_impl_in_fw(&mut fw, &impl_val, impl_ty);
        fw.emit_term(&format!("ret ptr {}", dict.repr));
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl.env) {{\n{fw}}}"
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            slice::from_ref(eff_cl),
        )
    }
}

fn is_fun_or_forall_ty(ty: &TypeRef) -> bool {
    let mut cur = ty;
    while let IrType::Forall { body, .. } = &**cur {
        cur = body;
    }
    matches!(&**cur, IrType::Fun { .. })
}
