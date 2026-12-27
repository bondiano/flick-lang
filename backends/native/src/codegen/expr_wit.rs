//! WIT core-Wasm foreign import lowering (`foreign pure ... from "wit:..." "..."`)
//! via LLVM `wasm-import-module` and `wasm-import-name` attributes (`#2537`).

use flick_ir::{ItemKind, Span, TypeRef};

use super::CodegenError;
use super::expr::{FnLower, format_call_args};
use super::numeric::LlvmVal;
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
        let (param_refs, ret_ref) = split_fun_type(&ty, evaled.len());
        if param_refs.len() != evaled.len() {
            return Err(CodegenError::at(
                span,
                format!(
                    "WIT import `{wit_mod}#{wit_name}` expected {} argument(s), got {}",
                    param_refs.len(),
                    evaled.len()
                ),
            ));
        }
        let mut abi_params = Vec::with_capacity(param_refs.len());
        let mut call_vals = Vec::with_capacity(param_refs.len());
        for (p_ref, arg_val) in param_refs.iter().zip(evaled) {
            let internal_ty = llvm_type_of_ref_unboxed(self.program, self.catalog, p_ref);
            let abi_ty = if internal_ty.is_agg() {
                LlvmType::Ptr
            } else {
                internal_ty
            };
            abi_params.push(abi_ty);
            let coerced = self.coerce(arg_val.clone(), internal_ty);
            let boxed = if internal_ty == abi_ty {
                coerced
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &coerced)
            };
            call_vals.push(boxed);
        }
        let internal_ret = llvm_type_of_ref_unboxed(self.program, self.catalog, &ret_ref);
        let abi_ret = if internal_ret.is_agg() {
            LlvmType::Ptr
        } else {
            internal_ret
        };
        let sym = self
            .mw
            .declare_wasm_import(&wit_mod, &wit_name, &abi_params, abi_ret);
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
}
