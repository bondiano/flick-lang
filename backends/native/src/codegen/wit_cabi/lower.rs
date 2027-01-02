//! WIT Canonical ABI linear-memory lowering from native `wasm32` LLVM values.

use wit_parser::Type;

use super::super::ir_writer::{FuncWriter, ModuleWriter};
use super::super::numeric::LlvmVal;
use super::super::ownership::{emit_release_val, emit_retain_val};
use super::super::runtime_calls::RuntimeEmitter;
use super::super::types::LlvmType;
use super::super::unboxed::{
    UnboxedCatalog, emit_extract_unboxed_field, emit_test_unboxed_tag, emit_unbox_value,
};
use super::super::wit_shape::{WitCase, WitKind, WitShape};
use super::export::adapt_llvm_val;
use super::{HelperRegistry, emit_byte_gep};

pub(super) fn emit_lower_fn(
    fn_name: &str,
    shape: &WitShape,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) {
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let val = LlvmVal::new(shape.llvm_ty, "%val");
    emit_lower_body(&mut fw, &val, "%dst", shape, helpers, catalog, mw, rt);
    fw.emit_term("ret void");
    let ir = format!(
        "define internal void @{fn_name}({} %val, ptr %dst) {{\n{}}}",
        shape.llvm_ty.ir_name(),
        fw
    );
    mw.push_function(&ir);
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatches memory lowering across all Component Model Canonical ABI type kinds"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "lowers one WIT shape into linear memory across helpers, catalog, and runtime"
)]
pub(super) fn emit_lower_body(
    fw: &mut FuncWriter,
    val: &LlvmVal,
    dst: &str,
    shape: &WitShape,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) {
    match &shape.kind {
        WitKind::Unit => {}
        WitKind::Identity(inner) => emit_lower_body(fw, val, dst, inner, helpers, catalog, mw, rt),
        WitKind::Scalar(Type::Bool) => {
            let b = fw.fresh_reg("sb");
            fw.emit(&format!("{b} = zext i1 {} to i8", val.repr));
            fw.emit(&format!("store i8 {b}, ptr {dst}"));
        }
        WitKind::Scalar(_) => {
            fw.emit(&format!(
                "store {} {}, ptr {dst}",
                val.ty.ir_name(),
                val.repr
            ));
        }
        WitKind::String => {
            let ok = fw.fresh_reg("str.ok");
            let is0 = fw.fresh_reg("str.bad");
            let lbl_bad = fw.fresh_label("ls.bad");
            let lbl_ok = fw.fresh_label("ls.ok");
            fw.emit(&format!(
                "{ok} = call i32 @flick_cabi_lower_utf16_borrowed(ptr {}, ptr {dst})",
                val.repr
            ));
            fw.emit(&format!("{is0} = icmp eq i32 {ok}, 0"));
            fw.emit_term(&format!("br i1 {is0}, label %{lbl_bad}, label %{lbl_ok}"));
            fw.start_block(&lbl_bad);
            fw.emit("call void @llvm.trap()");
            fw.emit_term("unreachable");
            fw.start_block(&lbl_ok);
        }
        WitKind::Bytes => {
            rt.require_bytes(mw);
            let len = fw.fresh_reg("by.len");
            let src_p = fw.fresh_reg("by.src");
            let buf = fw.fresh_reg("by.buf");
            let buf_i = fw.fresh_reg("by.bufi");
            let len_p = emit_byte_gep(fw, dst, 4);
            fw.emit(&format!(
                "{len} = call i32 @flick_bytes_len(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "{src_p} = call ptr @flick_bytes_data(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "{buf} = call ptr @cabi_realloc(ptr null, i32 0, i32 1, i32 {len})"
            ));
            fw.emit(&format!(
                "call void @llvm.memcpy.p0.p0.i32(ptr {buf}, ptr {src_p}, i32 {len}, i1 false)"
            ));
            fw.emit(&format!("{buf_i} = ptrtoint ptr {buf} to i32"));
            fw.emit(&format!("store i32 {buf_i}, ptr {dst}"));
            fw.emit(&format!("store i32 {len}, ptr {len_p}"));
        }
        WitKind::List {
            elem,
            storage_ty,
            elem_size,
            elem_kind,
        } => emit_lower_list(
            fw,
            val,
            dst,
            elem,
            *storage_ty,
            *elem_size,
            *elem_kind,
            helpers,
            catalog,
            mw,
            rt,
        ),
        WitKind::Product {
            members,
            flick_slot_tys,
        } => {
            for m in members {
                let fval = match val.ty {
                    LlvmType::Agg(agg_id) => {
                        emit_extract_unboxed_field(catalog, fw, val, agg_id, 0, m.flick_index)
                    }
                    LlvmType::Ptr => rt.emit_load_aggregate_field(
                        fw,
                        catalog,
                        val,
                        flick_slot_tys,
                        m.flick_index,
                    ),
                    _ => val.clone(),
                };
                let (call_val, rel_adapted) = if fval.ty == m.shape.llvm_ty {
                    (fval, false)
                } else {
                    emit_retain_val(catalog, mw, rt, fw, &fval);
                    (
                        adapt_llvm_val(catalog, mw, rt, fw, fval, m.shape.llvm_ty),
                        true,
                    )
                };
                let (_, lower_sym) = helpers.names(&m.shape);
                let fp = emit_byte_gep(fw, dst, m.canonical_offset);
                fw.emit(&format!(
                    "call void @{lower_sym}({} {}, ptr {fp})",
                    call_val.ty.ir_name(),
                    call_val.repr
                ));
                if rel_adapted {
                    emit_release_val(catalog, mw, rt, fw, &call_val);
                }
            }
        }
        WitKind::Flags {
            bit_to_flick_slot,
            flick_slot_count,
        } => {
            let slot_tys = vec![LlvmType::I1; *flick_slot_count];
            let num_words = bit_to_flick_slot.len().div_ceil(32).max(1);
            for w_idx in 0..num_words {
                let mut acc = String::from("0");
                let base_bit = w_idx * 32;
                let end_bit = (base_bit + 32).min(bit_to_flick_slot.len());
                for (bit_pos, &slot_idx) in bit_to_flick_slot[base_bit..end_bit].iter().enumerate()
                {
                    let bval = match val.ty {
                        LlvmType::Agg(agg_id) => {
                            emit_extract_unboxed_field(catalog, fw, val, agg_id, 0, slot_idx)
                        }
                        LlvmType::Ptr => {
                            rt.emit_load_aggregate_field(fw, catalog, val, &slot_tys, slot_idx)
                        }
                        _ => LlvmVal::new(LlvmType::I1, "false"),
                    };
                    let bit32 = fw.fresh_reg("fb32");
                    let shifted = fw.fresh_reg("fsh");
                    let next = fw.fresh_reg("for");
                    fw.emit(&format!("{bit32} = zext i1 {} to i32", bval.repr));
                    fw.emit(&format!("{shifted} = shl i32 {bit32}, {bit_pos}"));
                    fw.emit(&format!("{next} = or i32 {acc}, {shifted}"));
                    acc = next;
                }
                let wp = emit_byte_gep(fw, dst, u32::try_from(w_idx * 4).unwrap_or(0));
                if shape.size == 1 {
                    let t = fw.fresh_reg("fl8");
                    fw.emit(&format!("{t} = trunc i32 {acc} to i8"));
                    fw.emit(&format!("store i8 {t}, ptr {wp}"));
                } else if shape.size == 2 {
                    let t = fw.fresh_reg("fl16");
                    fw.emit(&format!("{t} = trunc i32 {acc} to i16"));
                    fw.emit(&format!("store i16 {t}, ptr {wp}"));
                } else {
                    fw.emit(&format!("store i32 {acc}, ptr {wp}"));
                }
            }
        }
        WitKind::Variant { width, cases } => {
            emit_lower_variant(fw, val, dst, *width, cases, helpers, catalog, mw, rt);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits counted loop lowering boxed or unboxed flick_array_t into canonical list"
)]
fn emit_lower_list(
    fw: &mut FuncWriter,
    val: &LlvmVal,
    dst: &str,
    elem: &WitShape,
    storage_ty: LlvmType,
    elem_size: u32,
    elem_kind: u32,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) {
    rt.require_array(mw);
    let len = fw.fresh_reg("lw.len");
    let total = fw.fresh_reg("lw.tot");
    let buf = fw.fresh_reg("lw.buf");
    let buf_i = fw.fresh_reg("lw.bufi");
    let len_p = emit_byte_gep(fw, dst, 4);
    let data = fw.fresh_reg("lw.data");
    fw.emit(&format!(
        "{len} = call i32 @flick_array_len(ptr {})",
        val.repr
    ));
    fw.emit(&format!("{total} = mul i32 {len}, {}", elem.size));
    fw.emit(&format!(
        "{buf} = call ptr @cabi_realloc(ptr null, i32 0, i32 {}, i32 {total})",
        elem.align.max(1)
    ));
    fw.emit(&format!("{buf_i} = ptrtoint ptr {buf} to i32"));
    fw.emit(&format!("store i32 {buf_i}, ptr {dst}"));
    fw.emit(&format!("store i32 {len}, ptr {len_p}"));
    fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        val.repr
    ));

    let idx_slot = fw.fresh_reg("lw.is");
    fw.emit_alloca(&idx_slot, "i32");
    fw.emit(&format!("store i32 0, ptr {idx_slot}"));
    let dyn_box = if elem_kind == 1 {
        None
    } else {
        let ek = fw.fresh_reg("lw.ek");
        let is_box = fw.fresh_reg("lw.isb");
        fw.emit(&format!(
            "{ek} = call i32 @flick_array_elem_kind(ptr {})",
            val.repr
        ));
        fw.emit(&format!("{is_box} = icmp eq i32 {ek}, 1"));
        Some(is_box)
    };
    let lbl_cond = fw.fresh_label("lw.cond");
    let lbl_body = fw.fresh_label("lw.body");
    let lbl_done = fw.fresh_label("lw.done");
    fw.emit_term(&format!("br label %{lbl_cond}"));

    fw.start_block(&lbl_cond);
    let idx = fw.fresh_reg("lw.i");
    let more = fw.fresh_reg("lw.more");
    fw.emit(&format!("{idx} = load i32, ptr {idx_slot}"));
    fw.emit(&format!("{more} = icmp ult i32 {idx}, {len}"));
    fw.emit_term(&format!(
        "br i1 {more}, label %{lbl_body}, label %{lbl_done}"
    ));

    fw.start_block(&lbl_body);
    let canon_off = fw.fresh_reg("lw.coff");
    let elem_dst = fw.fresh_reg("lw.edst");
    fw.emit(&format!("{canon_off} = mul i32 {idx}, {}", elem.size));
    fw.emit(&format!(
        "{elem_dst} = getelementptr inbounds i8, ptr {buf}, i32 {canon_off}"
    ));
    let (_, lower_sym) = helpers.names(elem);
    if elem_kind == 1 {
        let p = fw.fresh_reg("lw.ep");
        fw.emit(&format!(
            "{p} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {idx})",
            val.repr
        ));
        let ptr_val = LlvmVal::new(LlvmType::Ptr, p);
        let elem_val = if elem.llvm_ty == LlvmType::Ptr {
            ptr_val.clone()
        } else {
            emit_unbox_value(catalog, mw, rt, fw, &ptr_val, elem.llvm_ty, false)
        };
        fw.emit(&format!(
            "call void @{lower_sym}({} {}, ptr {elem_dst})",
            elem_val.ty.ir_name(),
            elem_val.repr
        ));
        if elem.llvm_ty != LlvmType::Ptr {
            emit_release_val(catalog, mw, rt, fw, &elem_val);
        }
        emit_release_val(catalog, mw, rt, fw, &ptr_val);
    } else if let Some(is_box) = dyn_box {
        let lbl_box = fw.fresh_label("lw.box");
        let lbl_raw = fw.fresh_label("lw.raw");
        let lbl_step = fw.fresh_label("lw.step");
        fw.emit_term(&format!(
            "br i1 {is_box}, label %{lbl_box}, label %{lbl_raw}"
        ));

        fw.start_block(&lbl_box);
        let p = fw.fresh_reg("lw.bp");
        fw.emit(&format!(
            "{p} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {idx})",
            val.repr
        ));
        let ptr_val = LlvmVal::new(LlvmType::Ptr, p);
        let box_val = emit_unbox_value(catalog, mw, rt, fw, &ptr_val, elem.llvm_ty, false);
        fw.emit(&format!(
            "call void @{lower_sym}({} {}, ptr {elem_dst})",
            box_val.ty.ir_name(),
            box_val.repr
        ));
        emit_release_val(catalog, mw, rt, fw, &box_val);
        emit_release_val(catalog, mw, rt, fw, &ptr_val);
        fw.emit_term(&format!("br label %{lbl_step}"));

        fw.start_block(&lbl_raw);
        let src_off = fw.fresh_reg("lw.soff");
        let src_p = fw.fresh_reg("lw.sp");
        let loaded = fw.fresh_reg("lw.ev");
        fw.emit(&format!("{src_off} = mul i32 {idx}, {elem_size}"));
        fw.emit(&format!(
            "{src_p} = getelementptr inbounds i8, ptr {data}, i32 {src_off}"
        ));
        fw.emit(&format!(
            "{loaded} = load {}, ptr {src_p}",
            storage_ty.ir_name()
        ));
        fw.emit(&format!(
            "call void @{lower_sym}({} {loaded}, ptr {elem_dst})",
            storage_ty.ir_name()
        ));
        fw.emit_term(&format!("br label %{lbl_step}"));

        fw.start_block(&lbl_step);
    }
    let next_i = fw.fresh_reg("lw.ni");
    fw.emit(&format!("{next_i} = add i32 {idx}, 1"));
    fw.emit(&format!("store i32 {next_i}, ptr {idx_slot}"));
    fw.emit_term(&format!("br label %{lbl_cond}"));

    fw.start_block(&lbl_done);
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits Flick tag dispatch lowering variant/option/result/enum"
)]
fn emit_lower_variant(
    fw: &mut FuncWriter,
    val: &LlvmVal,
    dst: &str,
    width: u32,
    cases: &[WitCase],
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) {
    let lbl_done = fw.fresh_label("vw.done");
    for (wit_disc, case) in cases.iter().enumerate() {
        let is_match = match val.ty {
            LlvmType::I32 => {
                let c = fw.fresh_reg("vtag.c");
                fw.emit(&format!(
                    "{c} = icmp eq i32 {}, {}",
                    val.repr, case.flick_tag
                ));
                LlvmVal::new(LlvmType::I1, c)
            }
            LlvmType::Agg(agg_id) => {
                emit_test_unboxed_tag(catalog, fw, val, agg_id, case.flick_tag)
            }
            LlvmType::Ptr => {
                let t = rt.emit_load_ctor_tag(fw, val);
                let c = fw.fresh_reg("vtag.c");
                fw.emit(&format!("{c} = icmp eq i32 {}, {}", t.repr, case.flick_tag));
                LlvmVal::new(LlvmType::I1, c)
            }
            _ => LlvmVal::new(LlvmType::I1, "false"),
        };
        let lbl_hit = fw.fresh_label(&format!("vw.c{wit_disc}"));
        let lbl_next = fw.fresh_label(&format!("vw.n{wit_disc}"));
        fw.emit_term(&format!(
            "br i1 {}, label %{lbl_hit}, label %{lbl_next}",
            is_match.repr
        ));
        fw.start_block(&lbl_hit);
        match width {
            1 => fw.emit(&format!("store i8 {wit_disc}, ptr {dst}")),
            2 => fw.emit(&format!("store i16 {wit_disc}, ptr {dst}")),
            _ => fw.emit(&format!("store i32 {wit_disc}, ptr {dst}")),
        }
        if let Some(m) = &case.payload {
            let pval = match val.ty {
                LlvmType::Agg(agg_id) => {
                    emit_extract_unboxed_field(catalog, fw, val, agg_id, case.flick_tag, 0)
                }
                LlvmType::Ptr => {
                    rt.emit_load_aggregate_field(fw, catalog, val, &case.flick_field_tys, 0)
                }
                _ => val.clone(),
            };
            let (call_val, rel_adapted) = if pval.ty == m.shape.llvm_ty {
                (pval, false)
            } else {
                emit_retain_val(catalog, mw, rt, fw, &pval);
                (
                    adapt_llvm_val(catalog, mw, rt, fw, pval, m.shape.llvm_ty),
                    true,
                )
            };
            let (_, lower_sym) = helpers.names(&m.shape);
            let fp = emit_byte_gep(fw, dst, m.canonical_offset);
            fw.emit(&format!(
                "call void @{lower_sym}({} {}, ptr {fp})",
                call_val.ty.ir_name(),
                call_val.repr
            ));
            if rel_adapted {
                emit_release_val(catalog, mw, rt, fw, &call_val);
            }
        }
        fw.emit_term(&format!("br label %{lbl_done}"));
        fw.start_block(&lbl_next);
    }
    fw.emit("call void @llvm.trap()");
    fw.emit_term("unreachable");
    fw.start_block(&lbl_done);
}
