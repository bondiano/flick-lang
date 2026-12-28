//! WIT Canonical ABI guest export wrappers, `cabi_post_*`, and WASI `run` export.

use std::collections::BTreeMap;

use flick_backend::Entry;
use flick_backend_support::specialize::{SpecializedProgram, SymbolId};
use wit_parser::abi::AbiVariant;
use wit_parser::{Function as WitFunction, WasmExport, WasmExportKind, WorldKey};

use crate::component::world::WitWorld;

use super::super::CodegenError;
use super::super::ir_writer::{FuncWriter, ModuleWriter};
use super::super::numeric::LlvmVal;
use super::super::ownership::emit_release_val;
use super::super::runtime_calls::RuntimeEmitter;
use super::super::tail_trampoline::FnSig;
use super::super::types::LlvmType;
use super::super::unboxed::{UnboxedCatalog, emit_box_value, emit_coerce_agg, emit_unbox_value};
use super::super::wasm_err::WasmFailPlan;
use super::super::wit_flat::{FlatPlan, FlatTy};
use super::super::wit_shape::WitCallShape;
use super::{ABI, HelperRegistry, emit_byte_gep};

#[expect(
    clippy::too_many_arguments,
    reason = "emits WASI command run and post-return exports"
)]
pub(super) fn emit_wasi_export(
    world: &WitWorld,
    entry: &Entry,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    wasm_fail_plan: &WasmFailPlan,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    wit_exports: &mut Vec<String>,
) -> Result<(), CodegenError> {
    let root_key = (entry.symbol.module.clone(), entry.symbol.name.clone());
    let sym = specialized.roots.get(&root_key).ok_or_else(|| {
        CodegenError::program(format!(
            "WASI entry `{}.{}` was not specialized",
            root_key.0, root_key.1
        ))
    })?;
    let sig = sigs
        .get(sym)
        .ok_or_else(|| CodegenError::program(format!("missing LLVM signature for `{sym}`")))?;
    let trap_on_err = wasm_fail_plan.fn_may_fail(sym);
    declare_flick_target(mw, sig);

    let (iface, func) = world
        .functions(false)
        .into_iter()
        .next()
        .ok_or_else(|| CodegenError::program("WASI command world has no run export"))?;
    let normal_name = world.resolve.wasm_export_name(
        ABI,
        WasmExport::Func {
            interface: iface,
            func,
            kind: WasmExportKind::Normal,
        },
    );
    let post_name = world.resolve.wasm_export_name(
        ABI,
        WasmExport::Func {
            interface: iface,
            func,
            kind: WasmExportKind::PostReturn,
        },
    );

    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    fw.emit("call void @__flick_cabi_enter()");
    let arg_ir = if sig.params.is_empty() {
        String::new()
    } else {
        format!(
            "{} {}",
            sig.params[0].1.ir_name(),
            sig.params[0].1.zero_lit()
        )
    };
    let r = fw.fresh_reg("wasi.r");
    fw.emit(&format!(
        "{r} = call {} @{}({arg_ir})",
        sig.ret.ir_name(),
        sig.llvm_name
    ));
    if trap_on_err {
        emit_export_err_trap(&mut fw, mw, rt);
    }
    fw.emit_ret(LlvmType::I32, "0");

    let normal_attr = mw.register_wasm_export_attr(&normal_name);
    let normal_sym = "__flick_wasi_run";
    mw.push_function(&format!(
        "define dso_local i32 @{normal_sym}() #{normal_attr} {{\n{}}}",
        fw.buf
    ));
    wit_exports.push(normal_sym.into());

    let post_attr = mw.register_wasm_export_attr(&post_name);
    let post_sym = "__flick_wasi_run_post";
    mw.push_function(&format!(
        "define dso_local void @{post_sym}(i32 %res) #{post_attr} {{\nentry:\n  call void @__flick_cabi_close()\n  ret void\n}}"
    ));
    wit_exports.push(post_sym.into());
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits Canonical ABI WIT export wrapper and post-return export"
)]
pub(super) fn emit_wit_export(
    world: &WitWorld,
    iface: Option<&WorldKey>,
    func: &WitFunction,
    idx: usize,
    call_shape: &WitCallShape,
    sig: &FnSig,
    trap_on_err: bool,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    wit_exports: &mut Vec<String>,
) -> Result<(), CodegenError> {
    declare_flick_target(mw, sig);
    let wasm_sig = world.resolve.wasm_signature(AbiVariant::GuestExport, func);
    let canon_params: Vec<FlatTy> = wasm_sig
        .params
        .iter()
        .copied()
        .map(FlatTy::from_wit)
        .collect();
    let canon_results: Vec<FlatTy> = wasm_sig
        .results
        .iter()
        .copied()
        .map(FlatTy::from_wit)
        .collect();

    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    fw.emit("call void @__flick_cabi_enter()");

    let (offsets, _, _) = call_shape
        .param_record_layout()
        .map_err(CodegenError::program)?;
    let mut flat_cursor = 0usize;
    let mut flick_args = Vec::with_capacity(call_shape.params.len().max(1));

    if call_shape.params.is_empty() {
        if !sig.params.is_empty() {
            flick_args.push(LlvmVal::new(sig.params[0].1, sig.params[0].1.zero_lit()));
        }
    } else {
        for (p_idx, param) in call_shape.params.iter().enumerate() {
            let mem_ptr = if wasm_sig.indirect_params {
                let base = fw.fresh_reg("ep.base");
                fw.emit(&format!("{base} = inttoptr i32 %p.0 to ptr"));
                emit_byte_gep(&mut fw, &base, offsets[p_idx])
            } else {
                let plan = FlatPlan::new(param);
                let lanes = plan.types();
                if canon_params.get(flat_cursor..flat_cursor + lanes.len())
                    != Some(lanes.as_slice())
                {
                    return Err(CodegenError::program(
                        "canonical export parameter lanes disagree with WIT",
                    ));
                }
                let regs: Vec<(String, FlatTy)> = lanes
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| (format!("%p.{}", flat_cursor + i), ty))
                    .collect();
                flat_cursor += regs.len();
                let buf = fw.fresh_reg("ep.buf");
                fw.emit(&format!(
                    "{buf} = call ptr @cabi_realloc(ptr null, i32 0, i32 {}, i32 {})",
                    param.align.max(1),
                    param.size.max(1)
                ));
                plan.emit_spill(&mut fw, &buf, &regs);
                buf
            };
            let (lift_sym, _) = helpers.names(param);
            let lifted = fw.fresh_reg("ep.val");
            fw.emit(&format!(
                "{lifted} = call {} @{lift_sym}(ptr {mem_ptr})",
                param.llvm_ty.ir_name()
            ));
            let val = LlvmVal::new(param.llvm_ty, lifted);
            let target_ty = sig.params.get(p_idx).map_or(param.llvm_ty, |(_, t)| *t);
            let adapted = adapt_llvm_val(catalog, mw, rt, &mut fw, val, target_ty);
            flick_args.push(adapted);
        }
    }

    let arg_ir: Vec<String> = flick_args
        .iter()
        .map(|v| format!("{} {}", v.ty.ir_name(), v.repr))
        .collect();
    let call_res = fw.fresh_reg("ex.r");
    fw.emit(&format!(
        "{call_res} = call {} @{}({})",
        sig.ret.ir_name(),
        sig.llvm_name,
        arg_ir.join(", ")
    ));
    if trap_on_err {
        emit_export_err_trap(&mut fw, mw, rt);
    }

    let ret_val = LlvmVal::new(sig.ret, call_res);
    let ret_ir_ty = match canon_results.as_slice() {
        [] => "void".to_owned(),
        [one] => one.ir_name().to_owned(),
        _ => {
            return Err(CodegenError::program(format!(
                "multi-value WIT export result unsupported for `{}`",
                func.name
            )));
        }
    };

    if let Some(res_shape) = &call_shape.result {
        let adapted = adapt_llvm_val(catalog, mw, rt, &mut fw, ret_val, res_shape.llvm_ty);
        let out_buf = fw.fresh_reg("ex.out");
        fw.emit(&format!(
            "{out_buf} = call ptr @cabi_realloc(ptr null, i32 0, i32 {}, i32 {})",
            res_shape.align.max(1),
            res_shape.size.max(1)
        ));
        let (_, lower_sym) = helpers.names(res_shape);
        fw.emit(&format!(
            "call void @{lower_sym}({} {}, ptr {out_buf})",
            adapted.ty.ir_name(),
            adapted.repr
        ));
        emit_release_val(catalog, mw, rt, &mut fw, &adapted);
        if wasm_sig.retptr {
            let out_i = fw.fresh_reg("ex.outi");
            fw.emit(&format!("{out_i} = ptrtoint ptr {out_buf} to i32"));
            fw.emit_ret(LlvmType::I32, &out_i);
        } else {
            let plan = FlatPlan::new(res_shape);
            let reloaded = plan.emit_reload(&mut fw, &out_buf);
            if let Some((reg, ty)) = reloaded.into_iter().next() {
                fw.emit_ret(ty.to_llvm(), &reg);
            } else {
                fw.emit_term("ret void");
            }
        }
    } else {
        fw.emit_term("ret void");
    }

    let param_sig: Vec<String> = canon_params
        .iter()
        .enumerate()
        .map(|(i, t)| format!("{} %p.{i}", t.ir_name()))
        .collect();
    let normal_wit_name = world.resolve.wasm_export_name(
        ABI,
        WasmExport::Func {
            interface: iface,
            func,
            kind: WasmExportKind::Normal,
        },
    );
    let normal_attr = mw.register_wasm_export_attr(&normal_wit_name);
    let normal_sym = format!("__flick_wit_exp_{idx}");
    mw.push_function(&format!(
        "define dso_local {ret_ir_ty} @{normal_sym}({}) #{normal_attr} {{\n{}}}",
        param_sig.join(", "),
        fw.buf
    ));
    wit_exports.push(normal_sym);

    let post_wit_name = world.resolve.wasm_export_name(
        ABI,
        WasmExport::Func {
            interface: iface,
            func,
            kind: WasmExportKind::PostReturn,
        },
    );
    let post_attr = mw.register_wasm_export_attr(&post_wit_name);
    let post_sym = format!("__flick_wit_post_{idx}");
    let post_params: Vec<String> = canon_results
        .iter()
        .enumerate()
        .map(|(i, t)| format!("{} %r.{i}", t.ir_name()))
        .collect();
    mw.push_function(&format!(
        "define dso_local void @{post_sym}({}) #{post_attr} {{\nentry:\n  call void @__flick_cabi_close()\n  ret void\n}}",
        post_params.join(", ")
    ));
    wit_exports.push(post_sym);
    Ok(())
}

fn declare_flick_target(mw: &mut ModuleWriter, sig: &FnSig) {
    let params: Vec<String> = sig
        .params
        .iter()
        .map(|(_, t)| t.ir_name().into_owned())
        .collect();
    let decl = format!(
        "declare {} @{}({})",
        sig.ret.ir_name(),
        sig.llvm_name,
        params.join(", ")
    );
    mw.declare_extern(&sig.llvm_name, &decl);
}

fn emit_export_err_trap(fw: &mut FuncWriter, mw: &mut ModuleWriter, rt: &mut RuntimeEmitter) {
    rt.require_wasm_err(mw);
    rt.require_trap(mw);
    let pend = fw.fresh_reg("wexp.errp");
    let is_err = fw.fresh_reg("wexp.iserr");
    let lbl_trap = fw.fresh_label("wexp.trap");
    let lbl_ok = fw.fresh_label("wexp.ok");
    fw.emit(&format!("{pend} = call i32 @flick_wasm_err_pending()"));
    fw.emit(&format!("{is_err} = icmp ne i32 {pend}, 0"));
    fw.emit_term(&format!(
        "br i1 {is_err}, label %{lbl_trap}, label %{lbl_ok}"
    ));
    fw.start_block(&lbl_trap);
    fw.emit("call void @llvm.trap()");
    fw.emit_term("unreachable");
    fw.start_block(&lbl_ok);
}

pub(super) fn adapt_llvm_val(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: LlvmVal,
    target: LlvmType,
) -> LlvmVal {
    if val.ty == target {
        return val;
    }
    if let (LlvmType::Agg(from_id), LlvmType::Agg(to_id)) = (val.ty, target) {
        return emit_coerce_agg(catalog, mw, rt, fw, &val, from_id, to_id);
    }
    if target == LlvmType::Ptr {
        return emit_box_value(catalog, mw, rt, fw, &val);
    }
    if val.ty == LlvmType::Ptr {
        return emit_unbox_value(catalog, mw, rt, fw, &val, target, true);
    }
    val
}
