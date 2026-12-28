//! WIT core-Wasm foreign import lowering (`foreign pure ... from "wit:..." "..."`)
//! via LLVM `wasm-import-module` and `wasm-import-name` attributes (`#2537`).

use std::fmt::Write as _;

use flick_ir::{ItemKind, Span, TypeRef};

use super::CodegenError;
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
            .program
            .modules
            .iter()
            .find_map(|m| {
                (m.name == module).then(|| {
                    m.items.iter().find_map(|item| match &item.kind {
                        ItemKind::Foreign(f) if f.name == name => Some(f),
                        _ => None,
                    })
                })?
            })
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
        let closure_id = self.mw.source_map.len();
        let fn_name = format!("__flick_wit_cl_{closure_id}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: fn_name.clone(),
            file: "<closure:wit>".into(),
            line: 0,
            column: 0,
        });

        let mut env_field_types = Vec::with_capacity(1 + captured.len());
        env_field_types.push(LlvmType::Ptr);
        for val in &captured {
            env_field_types.push(val.ty);
        }

        let mut sub_fw = FuncWriter::new();
        sub_fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        let mut call_vals = Vec::with_capacity(internal_params.len());
        for (idx, &abi_ty) in abi_params.iter().enumerate().take(captured.len()) {
            let loaded = self.rt.emit_load_aggregate_field(
                &mut sub_fw,
                self.catalog,
                &env_ptr,
                &env_field_types,
                idx + 1,
            );
            if self.catalog.is_managed(loaded.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut sub_fw, &loaded);
            }
            let boxed = if loaded.ty == abi_ty {
                loaded
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut sub_fw, &loaded)
            };
            call_vals.push(boxed);
        }
        let remaining = &internal_params[captured.len()..];
        for (idx, &ity) in remaining.iter().enumerate() {
            let arg = LlvmVal::new(ity, format!("%p.{idx}"));
            let abi_ty = abi_params[captured.len() + idx];
            let boxed = if ity == abi_ty {
                arg
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut sub_fw, &arg)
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

        let mut hdr = String::from("ptr %cl.env");
        for (idx, &ity) in remaining.iter().enumerate() {
            let _ = write!(hdr, ", {} %p.{idx}", ity.ir_name());
        }
        let fn_ir = format!(
            "define internal {} @{fn_name}({hdr}) {{\n{}}}",
            internal_ret.ir_name(),
            sub_fw.buf
        );
        self.mw.push_function(&fn_ir);

        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &captured,
        )
    }
}
