//! WIT Canonical ABI linear-memory lifting into native `wasm32` LLVM values.

use std::fmt::Write as _;

use wit_parser::Type;

use super::super::ir_writer::{FuncWriter, ModuleWriter};
use super::super::numeric::LlvmVal;
use super::super::runtime_calls::{RuntimeEmitter, TAG_ADT, TAG_LIST};
use super::super::types::LlvmType;
use super::super::unboxed::{AggKind, UnboxedCatalog, emit_box_value, emit_construct_unboxed};
use super::super::wit_shape::{WitCase, WitKind, WitShape};
use super::export::adapt_llvm_val;
use super::{HelperRegistry, emit_byte_gep};

pub(super) fn emit_lift_fn(
    fn_name: &str,
    shape: &WitShape,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) {
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let res = emit_lift_body(&mut fw, "%src", shape, helpers, catalog, mw, rt);
    fw.emit_ret(shape.llvm_ty, &res.repr);
    let ir = format!(
        "define internal {} @{fn_name}(ptr %src) {{\n{}}}",
        shape.llvm_ty.ir_name(),
        fw
    );
    mw.push_function(&ir);
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatches memory lifting across all Component Model Canonical ABI type kinds"
)]
pub(super) fn emit_lift_body(
    fw: &mut FuncWriter,
    src: &str,
    shape: &WitShape,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) -> LlvmVal {
    match &shape.kind {
        WitKind::Unit => LlvmVal::new(LlvmType::I32, "0"),
        WitKind::Identity(inner) => emit_lift_body(fw, src, inner, helpers, catalog, mw, rt),
        WitKind::Scalar(ty) => emit_lift_scalar(fw, src, *ty, shape.llvm_ty),
        WitKind::String => {
            let units_i = fw.fresh_reg("su.i");
            let units_p = fw.fresh_reg("su.p");
            let len_p = emit_byte_gep(fw, src, 4);
            let len = fw.fresh_reg("sl");
            let lifted = fw.fresh_reg("str");
            let is_null = fw.fresh_reg("snull");
            let lbl_bad = fw.fresh_label("str.bad");
            let lbl_ok = fw.fresh_label("str.ok");
            fw.emit(&format!("{units_i} = load i32, ptr {src}"));
            fw.emit(&format!("{units_p} = inttoptr i32 {units_i} to ptr"));
            fw.emit(&format!("{len} = load i32, ptr {len_p}"));
            fw.emit(&format!(
                "{lifted} = call ptr @flick_cabi_lift_utf16(ptr {units_p}, i32 {len})"
            ));
            fw.emit(&format!("{is_null} = icmp eq ptr {lifted}, null"));
            fw.emit_term(&format!(
                "br i1 {is_null}, label %{lbl_bad}, label %{lbl_ok}"
            ));
            fw.start_block(&lbl_bad);
            fw.emit("call void @llvm.trap()");
            fw.emit_term("unreachable");
            fw.start_block(&lbl_ok);
            LlvmVal::new(LlvmType::Ptr, lifted)
        }
        WitKind::Bytes => {
            rt.require_bytes(mw);
            mw.declare_extern(
                "flick_cabi_lift_bytes",
                "declare ptr @flick_cabi_lift_bytes(i32, i32) nounwind",
            );
            let data_i = fw.fresh_reg("bu.i");
            let len_p = emit_byte_gep(fw, src, 4);
            let len = fw.fresh_reg("bl");
            let out = fw.fresh_reg("bytes");
            fw.emit(&format!("{data_i} = load i32, ptr {src}"));
            fw.emit(&format!("{len} = load i32, ptr {len_p}"));
            fw.emit(&format!(
                "{out} = call ptr @flick_cabi_lift_bytes(i32 {data_i}, i32 {len})"
            ));
            LlvmVal::new(LlvmType::Ptr, out)
        }
        WitKind::List {
            elem,
            storage_ty,
            elem_size,
            elem_kind,
        } => emit_lift_list(
            fw,
            src,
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
            let mut slot_vals: Vec<Option<LlvmVal>> = vec![None; flick_slot_tys.len()];
            for m in members {
                let (lift_sym, _) = helpers.names(&m.shape);
                let field_ptr = emit_byte_gep(fw, src, m.canonical_offset);
                let r = fw.fresh_reg("pfld");
                fw.emit(&format!(
                    "{r} = call {} @{lift_sym}(ptr {field_ptr})",
                    m.shape.llvm_ty.ir_name()
                ));
                slot_vals[m.flick_index] = Some(LlvmVal::new(m.shape.llvm_ty, r));
            }
            let vals: Vec<LlvmVal> = slot_vals
                .into_iter()
                .zip(flick_slot_tys)
                .map(|(v, &ty)| v.unwrap_or_else(|| LlvmVal::new(ty, ty.zero_lit())))
                .collect();
            match shape.llvm_ty {
                LlvmType::Agg(agg_id) => {
                    let expected = catalog.get(agg_id).fields.clone();
                    let adapted: Vec<LlvmVal> = vals
                        .into_iter()
                        .zip(expected)
                        .map(|(v, tty)| adapt_llvm_val(catalog, mw, rt, fw, v, tty))
                        .collect();
                    emit_construct_unboxed(catalog, fw, agg_id, 0, &adapted)
                }
                LlvmType::Ptr => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &vals),
                other => vals
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| LlvmVal::new(other, other.zero_lit())),
            }
        }
        WitKind::Flags {
            bit_to_flick_slot,
            flick_slot_count,
        } => {
            let mut bits = vec![LlvmVal::new(LlvmType::I1, "false"); *flick_slot_count];
            for (bit_idx, &slot_idx) in bit_to_flick_slot.iter().enumerate() {
                let word_off = u32::try_from(bit_idx / 32).unwrap_or(0) * 4;
                let wp = emit_byte_gep(fw, src, word_off);
                let w = if shape.size == 1 {
                    let r = fw.fresh_reg("fw8");
                    let e = fw.fresh_reg("fw32");
                    fw.emit(&format!("{r} = load i8, ptr {wp}"));
                    fw.emit(&format!("{e} = zext i8 {r} to i32"));
                    e
                } else if shape.size == 2 {
                    let r = fw.fresh_reg("fw16");
                    let e = fw.fresh_reg("fw32");
                    fw.emit(&format!("{r} = load i16, ptr {wp}"));
                    fw.emit(&format!("{e} = zext i16 {r} to i32"));
                    e
                } else {
                    let r = fw.fresh_reg("fw32");
                    fw.emit(&format!("{r} = load i32, ptr {wp}"));
                    r
                };
                let mask = 1u32 << (bit_idx % 32);
                let masked = fw.fresh_reg("fmask");
                let b = fw.fresh_reg("fbit");
                fw.emit(&format!("{masked} = and i32 {w}, {mask}"));
                fw.emit(&format!("{b} = icmp ne i32 {masked}, 0"));
                bits[slot_idx] = LlvmVal::new(LlvmType::I1, b);
            }
            match shape.llvm_ty {
                LlvmType::Agg(agg_id) => emit_construct_unboxed(catalog, fw, agg_id, 0, &bits),
                LlvmType::Ptr => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &bits),
                other => LlvmVal::new(other, other.zero_lit()),
            }
        }
        WitKind::Variant { width, cases } => emit_lift_variant(
            fw,
            src,
            *width,
            cases,
            shape.llvm_ty,
            helpers,
            catalog,
            mw,
            rt,
        ),
    }
}

fn emit_lift_scalar(fw: &mut FuncWriter, src: &str, ty: Type, llvm_ty: LlvmType) -> LlvmVal {
    match ty {
        Type::Bool => {
            let b = fw.fresh_reg("lb");
            let c = fw.fresh_reg("lbc");
            fw.emit(&format!("{b} = load i8, ptr {src}"));
            fw.emit(&format!("{c} = icmp ne i8 {b}, 0"));
            LlvmVal::new(LlvmType::I1, c)
        }
        Type::Char => {
            let v = fw.fresh_reg("lch");
            let hi = fw.fresh_reg("lch.hi");
            let s1 = fw.fresh_reg("lch.s1");
            let s2 = fw.fresh_reg("lch.s2");
            let sur = fw.fresh_reg("lch.sur");
            let bad = fw.fresh_reg("lch.bad");
            let lbl_bad = fw.fresh_label("ch.bad");
            let lbl_ok = fw.fresh_label("ch.ok");
            fw.emit(&format!("{v} = load i32, ptr {src}"));
            fw.emit(&format!("{hi} = icmp uge i32 {v}, 1114112"));
            fw.emit(&format!("{s1} = icmp uge i32 {v}, 55296"));
            fw.emit(&format!("{s2} = icmp ule i32 {v}, 57343"));
            fw.emit(&format!("{sur} = and i1 {s1}, {s2}"));
            fw.emit(&format!("{bad} = or i1 {hi}, {sur}"));
            fw.emit_term(&format!("br i1 {bad}, label %{lbl_bad}, label %{lbl_ok}"));
            fw.start_block(&lbl_bad);
            fw.emit("call void @llvm.trap()");
            fw.emit_term("unreachable");
            fw.start_block(&lbl_ok);
            LlvmVal::new(LlvmType::I32, v)
        }
        _ => {
            let r = fw.fresh_reg("lsc");
            fw.emit(&format!("{r} = load {}, ptr {src}", llvm_ty.ir_name()));
            LlvmVal::new(llvm_ty, r)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits counted loop lifting canonical list into flick_array_t"
)]
fn emit_lift_list(
    fw: &mut FuncWriter,
    src: &str,
    elem: &WitShape,
    storage_ty: LlvmType,
    elem_size: u32,
    elem_kind: u32,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) -> LlvmVal {
    rt.require_array(mw);
    let base_i = fw.fresh_reg("ll.bi");
    let base_p = fw.fresh_reg("ll.bp");
    let len_p = emit_byte_gep(fw, src, 4);
    let len = fw.fresh_reg("ll.len");
    fw.emit(&format!("{base_i} = load i32, ptr {src}"));
    fw.emit(&format!("{base_p} = inttoptr i32 {base_i} to ptr"));
    fw.emit(&format!("{len} = load i32, ptr {len_p}"));
    mw.declare_extern(
        "flick_cabi_check_list",
        "declare void @flick_cabi_check_list(i32, i32, i32) nounwind",
    );
    fw.emit(&format!(
        "call void @flick_cabi_check_list(i32 {base_i}, i32 {len}, i32 {})",
        elem.size
    ));
    let arr = super::super::collections_agg::emit_array_new_layout(
        catalog, mw, rt, fw, &len, &len, storage_ty, elem_size, elem_kind, TAG_LIST, "ll.arr",
    );
    let data = fw.fresh_reg("ll.data");
    fw.emit(&format!("{data} = call ptr @flick_array_data(ptr {arr})"));

    let idx_slot = fw.fresh_reg("ll.is");
    fw.emit_alloca(&idx_slot, "i32");
    fw.emit(&format!("store i32 0, ptr {idx_slot}"));
    let lbl_cond = fw.fresh_label("ll.cond");
    let lbl_body = fw.fresh_label("ll.body");
    let lbl_done = fw.fresh_label("ll.done");
    fw.emit_term(&format!("br label %{lbl_cond}"));

    fw.start_block(&lbl_cond);
    let idx = fw.fresh_reg("ll.i");
    let more = fw.fresh_reg("ll.more");
    fw.emit(&format!("{idx} = load i32, ptr {idx_slot}"));
    fw.emit(&format!("{more} = icmp ult i32 {idx}, {len}"));
    fw.emit_term(&format!(
        "br i1 {more}, label %{lbl_body}, label %{lbl_done}"
    ));

    fw.start_block(&lbl_body);
    let canon_off = fw.fresh_reg("ll.coff");
    let elem_src = fw.fresh_reg("ll.esrc");
    fw.emit(&format!("{canon_off} = mul i32 {idx}, {}", elem.size));
    fw.emit(&format!(
        "{elem_src} = getelementptr inbounds i8, ptr {base_p}, i32 {canon_off}"
    ));
    let (lift_sym, _) = helpers.names(elem);
    let lifted_raw = fw.fresh_reg("ll.val");
    fw.emit(&format!(
        "{lifted_raw} = call {} @{lift_sym}(ptr {elem_src})",
        elem.llvm_ty.ir_name()
    ));
    let lifted_val = LlvmVal::new(elem.llvm_ty, lifted_raw);
    if elem_kind == 1 {
        let boxed = if elem.llvm_ty == LlvmType::Ptr {
            lifted_val
        } else {
            emit_box_value(catalog, mw, rt, fw, &lifted_val)
        };
        fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {arr}, i32 {idx}, ptr {})",
            boxed.repr
        ));
    } else {
        let dst_off = fw.fresh_reg("ll.doff");
        let dst_p = fw.fresh_reg("ll.dp");
        fw.emit(&format!("{dst_off} = mul i32 {idx}, {elem_size}"));
        fw.emit(&format!(
            "{dst_p} = getelementptr inbounds i8, ptr {data}, i32 {dst_off}"
        ));
        fw.emit(&format!(
            "store {} {}, ptr {dst_p}",
            storage_ty.ir_name(),
            lifted_val.repr
        ));
    }
    let next_i = fw.fresh_reg("ll.ni");
    fw.emit(&format!("{next_i} = add i32 {idx}, 1"));
    fw.emit(&format!("store i32 {next_i}, ptr {idx_slot}"));
    fw.emit_term(&format!("br label %{lbl_cond}"));

    fw.start_block(&lbl_done);
    LlvmVal::new(LlvmType::Ptr, arr)
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits canonical discriminant switch lifting variant/option/result/enum"
)]
fn emit_lift_variant(
    fw: &mut FuncWriter,
    src: &str,
    width: u32,
    cases: &[WitCase],
    llvm_ty: LlvmType,
    helpers: &HelperRegistry,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) -> LlvmVal {
    let disc = match width {
        1 => {
            let r = fw.fresh_reg("vd8");
            let e = fw.fresh_reg("vd32");
            fw.emit(&format!("{r} = load i8, ptr {src}"));
            fw.emit(&format!("{e} = zext i8 {r} to i32"));
            e
        }
        2 => {
            let r = fw.fresh_reg("vd16");
            let e = fw.fresh_reg("vd32");
            fw.emit(&format!("{r} = load i16, ptr {src}"));
            fw.emit(&format!("{e} = zext i16 {r} to i32"));
            e
        }
        _ => {
            let r = fw.fresh_reg("vd32");
            fw.emit(&format!("{r} = load i32, ptr {src}"));
            r
        }
    };
    let lbl_trap = fw.fresh_label("vl.trap");
    let lbl_join = fw.fresh_label("vl.join");
    let mut case_labels = Vec::with_capacity(cases.len());
    let mut sw = format!("switch i32 {disc}, label %{lbl_trap} [");
    for idx in 0..cases.len() {
        let lbl = fw.fresh_label(&format!("vl.c{idx}"));
        let _ = write!(sw, " i32 {idx}, label %{lbl}");
        case_labels.push(lbl);
    }
    sw.push_str(" ]");
    fw.emit_term(&sw);

    let mut incoming: Vec<(String, String)> = Vec::with_capacity(cases.len());
    for (case, lbl) in cases.iter().zip(case_labels) {
        fw.start_block(&lbl);
        let fields: Vec<LlvmVal> = if let Some(m) = &case.payload {
            let (lift_sym, _) = helpers.names(&m.shape);
            let fp = emit_byte_gep(fw, src, m.canonical_offset);
            let r = fw.fresh_reg("vpl");
            fw.emit(&format!(
                "{r} = call {} @{lift_sym}(ptr {fp})",
                m.shape.llvm_ty.ir_name()
            ));
            vec![LlvmVal::new(m.shape.llvm_ty, r)]
        } else if case.unit_field {
            vec![LlvmVal::new(LlvmType::I32, "0")]
        } else {
            Vec::new()
        };
        let constructed = match llvm_ty {
            LlvmType::I32 => LlvmVal::new(LlvmType::I32, case.flick_tag.to_string()),
            LlvmType::Agg(agg_id) => {
                let layout = catalog.get(agg_id).clone();
                let expected: Vec<LlvmType> = match &layout.kind {
                    AggKind::Product => layout.fields,
                    AggKind::OptionTag { payload_ty, .. } => vec![*payload_ty],
                    AggKind::TaggedUniform { .. } => layout.fields.get(1..).unwrap_or(&[]).to_vec(),
                    AggKind::TaggedPacked { ctor_fields } => ctor_fields
                        .get(&case.flick_tag)
                        .cloned()
                        .unwrap_or_default(),
                };
                let adapted: Vec<LlvmVal> = fields
                    .into_iter()
                    .enumerate()
                    .map(|(idx, v)| {
                        expected
                            .get(idx)
                            .copied()
                            .map_or(v.clone(), |tty| adapt_llvm_val(catalog, mw, rt, fw, v, tty))
                    })
                    .collect();
                emit_construct_unboxed(catalog, fw, agg_id, case.flick_tag, &adapted)
            }
            LlvmType::Ptr => {
                let adapted: Vec<LlvmVal> = fields
                    .into_iter()
                    .enumerate()
                    .map(|(idx, v)| {
                        case.flick_field_tys
                            .get(idx)
                            .copied()
                            .map_or(v.clone(), |tty| adapt_llvm_val(catalog, mw, rt, fw, v, tty))
                    })
                    .collect();
                rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, case.flick_tag, &adapted)
            }
            other => LlvmVal::new(other, other.zero_lit()),
        };
        let end_lbl = fw.current_block.clone();
        fw.emit_term(&format!("br label %{lbl_join}"));
        incoming.push((constructed.repr, end_lbl));
    }

    fw.start_block(&lbl_trap);
    fw.emit("call void @llvm.trap()");
    fw.emit_term("unreachable");

    fw.start_block(&lbl_join);
    let res = fw.fresh_reg("vl.res");
    let mut phi = format!("{res} = phi {}", llvm_ty.ir_name());
    for (i, (val, blk)) in incoming.iter().enumerate() {
        if i > 0 {
            phi.push(',');
        }
        let _ = write!(phi, " [ {val}, %{blk} ]");
    }
    fw.emit(&phi);
    LlvmVal::new(llvm_ty, res)
}
