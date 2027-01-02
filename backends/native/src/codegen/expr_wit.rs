//! WIT core-Wasm foreign import lowering (`foreign pure ... from "wit:..." "..."`)
//! via LLVM `wasm-import-module` and `wasm-import-name` attributes (`#2537`).

use flick_ir::{Shape, Span, TypeRef};

use super::CodegenError;
use super::closure_abi::{closure_abi_tag, emit_boxed_closure_thunk, emit_dual_abi_closure};
use super::expr::{FnLower, format_call_args};
use super::ir_writer::{FuncWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::emit_retain_val;
use super::target::TargetKind;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};
use super::unboxed::{emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    fn lookup_wit_foreign(
        &self,
        module: &str,
        name: &str,
        arity: usize,
        span: Span,
    ) -> Result<(&str, &str, &TypeRef), CodegenError> {
        let unsupported = || {
            CodegenError::at(
                span,
                format!(
                    "unsupported foreign binding `{module}.{name}` (args={arity}) on native target `{}`",
                    self.rt.profile.triple
                ),
            )
        };
        let foreign = self
            .catalog
            .index
            .find_foreign(self.program, module, name)
            .ok_or_else(unsupported)?;
        let (wit_mod, wit_name) = foreign.binding.module_export().ok_or_else(unsupported)?;
        if !wit_mod.starts_with("wit:") {
            return Err(unsupported());
        }
        if self.rt.profile.kind != TargetKind::Wasm32 {
            return Err(CodegenError::at(
                span,
                format!(
                    "WIT foreign import `{wit_mod}#{wit_name}` requires a wasm32 target, not `{}`",
                    self.rt.profile.triple
                ),
            ));
        }
        // the cells of a range are no bytes that a host could have in place
        if (foreign.adapter.shapes.iter()).any(|shape| matches!(shape, Shape::Lent { .. })) {
            return Err(CodegenError::at(
                span,
                format!(
                    "`{module}.{name}` lends storage to its host, which a Wasm import cannot do: pass `Bytes`"
                ),
            ));
        }
        let ty = foreign.ty.as_ref().ok_or_else(|| {
            CodegenError::at(
                span,
                format!("WIT foreign import `{wit_mod}#{wit_name}` is missing a type signature"),
            )
        })?;
        Ok((wit_mod, wit_name, ty))
    }

    pub(super) fn lower_wit_foreign_call(
        &mut self,
        module: &str,
        name: &str,
        evaled: &[LlvmVal],
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let (wit_mod, wit_name, ty) = {
            let (m, n, t) = self.lookup_wit_foreign(module, name, evaled.len(), span)?;
            (m.to_owned(), n.to_owned(), t.clone())
        };
        let (param_refs, ret_ref) = split_fun_type(&ty, 64);
        if evaled.len() > param_refs.len() {
            return Err(CodegenError::at(
                span,
                format!(
                    "WIT import `{wit_mod}#{wit_name}` expected {} argument(s), got {}",
                    param_refs.len(),
                    evaled.len()
                ),
            ));
        }
        let mut internal_params = Vec::with_capacity(param_refs.len());
        let mut abi_params = Vec::with_capacity(param_refs.len());
        for p_ref in &param_refs {
            let internal_ty = llvm_type_of_ref_unboxed(self.program, self.catalog, p_ref);
            let abi_ty = if internal_ty.is_agg() {
                LlvmType::Ptr
            } else {
                internal_ty
            };
            internal_params.push(internal_ty);
            abi_params.push(abi_ty);
        }
        let internal_ret = llvm_type_of_ref_unboxed(self.program, self.catalog, &ret_ref);
        let abi_ret = if internal_ret.is_agg() {
            LlvmType::Ptr
        } else {
            internal_ret
        };
        let sym = if matches!(self.rt.profile.platform, "wasm32-component" | "wasm32-wasi") {
            let bridge = super::wit_cabi::wit_bridge_symbol(&wit_mod, &wit_name);
            let p_ir: Vec<String> = abi_params
                .iter()
                .map(|t| t.ir_name().into_owned())
                .collect();
            let decl = format!(
                "declare {} @{bridge}({})",
                abi_ret.ir_name(),
                p_ir.join(", ")
            );
            self.mw.declare_extern(&bridge, &decl);
            let import_key = (wit_mod.clone(), wit_name.clone());
            if !self.mw.wit_bridge_imports.contains(&import_key) {
                self.mw.wit_bridge_imports.push(import_key);
            }
            bridge
        } else {
            self.mw
                .declare_wasm_import(&wit_mod, &wit_name, &abi_params, abi_ret)
        };
        if evaled.len() < param_refs.len() {
            return Ok(self.emit_wit_closure(
                &sym,
                evaled,
                &internal_params,
                &abi_params,
                internal_ret,
                abi_ret,
            ));
        }
        let mut call_vals = Vec::with_capacity(param_refs.len());
        for ((&internal_ty, &abi_ty), arg_val) in
            internal_params.iter().zip(&abi_params).zip(evaled)
        {
            let coerced = self.coerce(arg_val.clone(), internal_ty);
            let boxed = if internal_ty == abi_ty {
                coerced
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &coerced)
            };
            call_vals.push(boxed);
        }
        let args_str = format_call_args(&call_vals);
        let res = self.fw.fresh_reg("wit");
        self.fw.emit(&format!(
            "{res} = call {} @{sym}({args_str})",
            abi_ret.ir_name()
        ));
        let raw_ret = LlvmVal::new(abi_ret, res);
        let final_ret = if internal_ret == abi_ret {
            raw_ret
        } else {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw_ret,
                internal_ret,
                true,
            )
        };
        Ok(final_ret)
    }

    fn emit_wit_closure(
        &mut self,
        sym: &str,
        evaled: &[LlvmVal],
        internal_params: &[LlvmType],
        abi_params: &[LlvmType],
        internal_ret: LlvmType,
        abi_ret: LlvmType,
    ) -> LlvmVal {
        let captured: Vec<LlvmVal> = evaled
            .iter()
            .zip(internal_params)
            .map(|(val, &ity)| self.coerce(val.clone(), ity))
            .collect();
        let base_id = self.mw.source_map.len();
        let cap_tys: Vec<LlvmType> = captured.iter().map(|v| v.ty).collect();
        let (abi_tag, boxed_sym, spec_sym) = self.emit_wit_pap_step(
            sym,
            &cap_tys,
            internal_params,
            abi_params,
            internal_ret,
            abi_ret,
            base_id,
            0,
        );
        let boxed_fn = LlvmVal::new(LlvmType::Ptr, format!("@{boxed_sym}"));
        let spec_fn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
        emit_dual_abi_closure(
            self.mw,
            &mut self.fw,
            self.catalog,
            self.rt,
            abi_tag,
            &boxed_fn,
            &spec_fn,
            &captured,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "emits one 1-arg curried WIT import partial-application step"
    )]
    fn emit_wit_pap_step(
        &mut self,
        sym: &str,
        cap_tys: &[LlvmType],
        internal_params: &[LlvmType],
        abi_params: &[LlvmType],
        internal_ret: LlvmType,
        abi_ret: LlvmType,
        base_id: usize,
        step: usize,
    ) -> (u32, String, String) {
        let fn_name = if step == 0 {
            format!("__flick_wit_cl_{base_id}")
        } else {
            format!("__flick_wit_cl_{base_id}_{step}")
        };
        self.mw.source_map.push(SourceMapEntry {
            symbol: fn_name.clone(),
            file: "<closure:wit>".into(),
            line: 0,
            column: 0,
        });

        let remaining = &internal_params[cap_tys.len()..];
        let next_ity = remaining[0];
        let is_last = remaining.len() == 1;
        let step_ret = if is_last { internal_ret } else { LlvmType::Ptr };
        let abi_tag = closure_abi_tag(self.catalog, Some(next_ity), step_ret);
        let header_ptrs = if abi_tag == 0 { 1 } else { 2 };

        let mut env_field_types = Vec::with_capacity(header_ptrs + cap_tys.len());
        for _ in 0..header_ptrs {
            env_field_types.push(LlvmType::Ptr);
        }
        env_field_types.extend_from_slice(cap_tys);

        let next_step = if is_last {
            None
        } else {
            let mut next_cap_tys = cap_tys.to_vec();
            next_cap_tys.push(next_ity);
            Some(self.emit_wit_pap_step(
                sym,
                &next_cap_tys,
                internal_params,
                abi_params,
                internal_ret,
                abi_ret,
                base_id,
                step + 1,
            ))
        };

        let mut sub_fw = FuncWriter::new();
        sub_fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let mut raw_vals = Vec::with_capacity(cap_tys.len() + 1);
        for idx in 0..cap_tys.len() {
            let loaded = self.rt.emit_load_aggregate_field(
                &mut sub_fw,
                self.catalog,
                &env_ptr,
                &env_field_types,
                idx + header_ptrs,
            );
            if self.catalog.is_managed(loaded.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut sub_fw, &loaded);
            }
            raw_vals.push(loaded);
        }
        raw_vals.push(LlvmVal::new(next_ity, "%p.0"));

        if let Some((next_tag, next_box, next_spec)) = next_step {
            let next_b = LlvmVal::new(LlvmType::Ptr, format!("@{next_box}"));
            let next_s = LlvmVal::new(LlvmType::Ptr, format!("@{next_spec}"));
            let next_cl = emit_dual_abi_closure(
                self.mw,
                &mut sub_fw,
                self.catalog,
                self.rt,
                next_tag,
                &next_b,
                &next_s,
                &raw_vals,
            );
            sub_fw.emit_ret(LlvmType::Ptr, &next_cl.repr);
        } else {
            let mut call_vals = Vec::with_capacity(raw_vals.len());
            for (val, &abi_ty) in raw_vals.into_iter().zip(abi_params) {
                let boxed = if val.ty == abi_ty {
                    val
                } else {
                    emit_box_value(self.catalog, self.mw, self.rt, &mut sub_fw, &val)
                };
                call_vals.push(boxed);
            }
            let args_str = format_call_args(&call_vals);
            let res = sub_fw.fresh_reg("wit");
            sub_fw.emit(&format!(
                "{res} = call {} @{sym}({args_str})",
                abi_ret.ir_name()
            ));
            let raw_ret = LlvmVal::new(abi_ret, res);
            let final_ret = if internal_ret == abi_ret {
                raw_ret
            } else {
                emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut sub_fw,
                    &raw_ret,
                    internal_ret,
                    true,
                )
            };
            sub_fw.emit_ret(internal_ret, &final_ret.repr);
        }

        let fn_ir = format!(
            "define internal {} @{fn_name}(ptr %cl.env, {} %p.0) {{\n{}}}",
            step_ret.ir_name(),
            next_ity.ir_name(),
            sub_fw
        );
        self.mw.push_function(&fn_ir);
        let boxed_name = if abi_tag == 0 {
            fn_name.clone()
        } else {
            emit_boxed_closure_thunk(
                self.catalog,
                self.mw,
                self.rt,
                &fn_name,
                Some(next_ity),
                step_ret,
            )
        };
        (abi_tag, boxed_name, fn_name)
    }
}
