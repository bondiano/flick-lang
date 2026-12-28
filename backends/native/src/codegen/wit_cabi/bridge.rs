//! WIT Canonical ABI import bridge emission (`__flick_wit_bridge_*`).

use wit_parser::abi::AbiVariant;
use wit_parser::{Function as WitFunction, WasmImport, WorldKey};

use crate::component::world::WitWorld;

use super::super::CodegenError;
use super::super::ir_writer::{FuncWriter, ModuleWriter};
use super::super::numeric::LlvmVal;
use super::super::ownership::emit_release_val;
use super::super::runtime_calls::RuntimeEmitter;
use super::super::types::LlvmType;
use super::super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};
use super::super::wit_flat::{FlatPlan, FlatTy};
use super::super::wit_shape::WitCallShape;
use super::{ABI, HelperRegistry, emit_byte_gep, wit_bridge_symbol};

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits full Canonical ABI import bridge for one WIT import"
)]
pub(super) fn emit_import_bridge(
    world: &WitWorld,
    iface: Option<&WorldKey>,
    func: &WitFunction,
    wit_mod: &str,
    wit_name: &str,
    call_shape: &WitCallShape,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) -> Result<(), CodegenError> {
    let sig = world.resolve.wasm_signature(AbiVariant::GuestImport, func);
    let (imp_mod, imp_field) = world.resolve.wasm_import_name(
        ABI,
        WasmImport::Func {
            interface: iface,
            func,
        },
    );
    let raw_params: Vec<LlvmType> = sig
        .params
        .iter()
        .copied()
        .map(|t| FlatTy::from_wit(t).to_llvm())
        .collect();
    let raw_ret: Option<LlvmType> = match sig.results.as_slice() {
        [] => None,
        [one] => Some(FlatTy::from_wit(*one).to_llvm()),
        _ => {
            return Err(CodegenError::program(format!(
                "multi-value WIT import result unsupported for `{wit_mod}#{wit_name}`"
            )));
        }
    };
    let raw_sym = format!("{}_raw", wit_bridge_symbol(wit_mod, wit_name));
    mw.declare_raw_wasm_import(&raw_sym, &imp_mod, &imp_field, &raw_params, raw_ret);

    let bridge_sym = wit_bridge_symbol(wit_mod, wit_name);
    let bridge_params: Vec<LlvmType> = if call_shape.params.is_empty() {
        vec![LlvmType::I32]
    } else {
        call_shape
            .params
            .iter()
            .map(|s| {
                if s.llvm_ty.is_agg() {
                    LlvmType::Ptr
                } else {
                    s.llvm_ty
                }
            })
            .collect()
    };
    let bridge_ret = call_shape.result.as_ref().map_or(LlvmType::I32, |s| {
        if s.llvm_ty.is_agg() {
            LlvmType::Ptr
        } else {
            s.llvm_ty
        }
    });

    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let mark = fw.fresh_reg("imp.mark");
    fw.emit(&format!("{mark} = call i32 @flick_arena_mark()"));

    let (offsets, rec_size, rec_align) = call_shape
        .param_record_layout()
        .map_err(CodegenError::program)?;
    let rec_ptr = fw.fresh_reg("imp.rec");
    fw.emit(&format!(
        "{rec_ptr} = call ptr @cabi_realloc(ptr null, i32 0, i32 {}, i32 {})",
        rec_align.max(1),
        rec_size.max(1)
    ));

    let mut flat_args: Vec<(String, FlatTy)> = Vec::new();
    for (idx, param) in call_shape.params.iter().enumerate() {
        let raw_arg = LlvmVal::new(bridge_params[idx], format!("%p.{idx}"));
        let flick_val = if param.llvm_ty.is_agg() {
            emit_unbox_value(catalog, mw, rt, &mut fw, &raw_arg, param.llvm_ty, true)
        } else {
            raw_arg
        };
        let slot_p = emit_byte_gep(&mut fw, &rec_ptr, offsets[idx]);
        let (_, lower_sym) = helpers.names(param);
        fw.emit(&format!(
            "call void @{lower_sym}({} {}, ptr {slot_p})",
            flick_val.ty.ir_name(),
            flick_val.repr
        ));
        emit_release_val(catalog, mw, rt, &mut fw, &flick_val);
        if !sig.indirect_params {
            let plan = FlatPlan::new(param);
            flat_args.extend(plan.emit_reload(&mut fw, &slot_p));
        }
    }

    let out_buf = call_shape.result.as_ref().map(|res| {
        let rp = fw.fresh_reg("imp.retp");
        fw.emit(&format!(
            "{rp} = call ptr @cabi_realloc(ptr null, i32 0, i32 {}, i32 {})",
            res.align.max(1),
            res.size.max(1)
        ));
        rp
    });

    let mut call_args = Vec::new();
    if sig.indirect_params {
        let ri = fw.fresh_reg("imp.reci");
        fw.emit(&format!("{ri} = ptrtoint ptr {rec_ptr} to i32"));
        call_args.push(format!("i32 {ri}"));
    } else {
        for (reg, ty) in &flat_args {
            call_args.push(format!("{} {reg}", ty.ir_name()));
        }
    }
    if sig.retptr {
        let rp = out_buf.as_ref().expect("retptr buffer");
        let rpi = fw.fresh_reg("imp.retpi");
        fw.emit(&format!("{rpi} = ptrtoint ptr {rp} to i32"));
        call_args.push(format!("i32 {rpi}"));
    }

    let raw_call_val = if let Some(rt_ty) = raw_ret {
        let r = fw.fresh_reg("imp.raw");
        fw.emit(&format!(
            "{r} = call {} @{raw_sym}({})",
            rt_ty.ir_name(),
            call_args.join(", ")
        ));
        Some((r, FlatTy::from_wit(sig.results[0])))
    } else {
        fw.emit(&format!("call void @{raw_sym}({})", call_args.join(", ")));
        None
    };

    // Host may have called `cm32p2_realloc` during the import call.
    fw.emit("store i32 0, ptr @__flick_cabi_pending, align 4");

    let out_val = if let (Some(res_shape), Some(rp)) = (&call_shape.result, &out_buf) {
        if !sig.retptr {
            let plan = FlatPlan::new(res_shape);
            if let Some((reg, fty)) = raw_call_val {
                plan.emit_spill(&mut fw, rp, &[(reg, fty)]);
            }
        }
        let (lift_sym, _) = helpers.names(res_shape);
        let lifted = fw.fresh_reg("imp.lifted");
        fw.emit(&format!(
            "{lifted} = call {} @{lift_sym}(ptr {rp})",
            res_shape.llvm_ty.ir_name()
        ));
        let v = LlvmVal::new(res_shape.llvm_ty, lifted);
        if res_shape.llvm_ty.is_agg() {
            emit_box_value(catalog, mw, rt, &mut fw, &v)
        } else {
            v
        }
    } else {
        LlvmVal::new(LlvmType::I32, "0")
    };

    fw.emit(&format!("call void @flick_arena_reset(i32 {mark})"));
    fw.emit_ret(bridge_ret, &out_val.repr);

    let param_sig: Vec<String> = bridge_params
        .iter()
        .enumerate()
        .map(|(i, t)| format!("{} %p.{i}", t.ir_name()))
        .collect();
    let ir = format!(
        "define dso_local {} @{bridge_sym}({}) {{\n{}}}",
        bridge_ret.ir_name(),
        param_sig.join(", "),
        fw.buf
    );
    mw.push_function(&ir);
    Ok(())
}
