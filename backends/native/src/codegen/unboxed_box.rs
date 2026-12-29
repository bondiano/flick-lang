//! Uniform boundary boxing and unboxing adapters for unboxed aggregates (`#2534`).
//!
//! Every field inside a heap-boxed `TAG_ADT` is stored as a uniformly boxed
//! `LlvmType::Ptr`, matching polymorphic ADT code (`Option.map`, `Show (Option a)`,
//! etc.) and allowing `emit_unbox_value` to recover any unboxed `Agg` safely without
//! reading past 0-field nullary variants.

use std::fmt::Write as _;
use std::slice;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT, TAG_BOX};
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog};
use super::unboxed_emit::{emit_extract_unboxed_field, unpack_i64_to_scalar};
pub use super::unboxed_unbox::emit_unbox_value;

/// Boxes an unboxed `LlvmType::Agg(agg_id)` (or scalar) into a heap `LlvmType::Ptr`
/// at a polymorphic or exported C-ABI boundary.
#[expect(
    clippy::too_many_lines,
    reason = "handles Product, OptionTag, TaggedUniform, and TaggedPacked uniform field boxing"
)]
pub fn emit_box_value(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) -> LlvmVal {
    match val.ty {
        LlvmType::Ptr => val.clone(),
        LlvmType::Agg(agg_id) => {
            let layout = catalog.get(agg_id);
            let agg_name = LlvmType::Agg(agg_id).ir_name();
            match &layout.kind {
                AggKind::Product => {
                    if let Some(labels) = &layout.record_labels {
                        rt.require_dict(mw);
                        let cap = labels.len();
                        let dreg = fw.fresh_reg("brec");
                        fw.emit(&format!("{dreg} = call ptr @flick_dict_new(i32 {cap})"));
                        for (i, label) in labels.iter().enumerate() {
                            let f = emit_extract_unboxed_field(catalog, fw, val, agg_id, 0, i);
                            let bf = emit_box_value(catalog, mw, rt, fw, &f);
                            let mut bytes = label.as_bytes().to_vec();
                            bytes.push(0);
                            let kptr = mw.intern_utf8(&bytes).0;
                            fw.emit(&format!(
                                "call void @flick_dict_set(ptr {dreg}, ptr {kptr}, ptr {})",
                                bf.repr
                            ));
                            emit_release_val(catalog, mw, rt, fw, &bf);
                        }
                        return LlvmVal::new(LlvmType::Ptr, dreg);
                    }
                    let fields: Vec<LlvmVal> = (0..layout.fields.len())
                        .map(|i| {
                            let f = emit_extract_unboxed_field(catalog, fw, val, agg_id, 0, i);
                            emit_box_value(catalog, mw, rt, fw, &f)
                        })
                        .collect();
                    rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &fields)
                }
                AggKind::OptionTag {
                    nullary_tag,
                    payload_tag,
                    payload_ty,
                } => {
                    let slot = fw.fresh_reg("bopt.s");
                    fw.emit_alloca(&slot, "ptr");
                    let flag = fw.fresh_reg("bflag");
                    fw.emit(&format!("{flag} = extractvalue {agg_name} {}, 0", val.repr));
                    let l_some = fw.fresh_label("bopt.some");
                    let l_none = fw.fresh_label("bopt.none");
                    let l_end = fw.fresh_label("bopt.end");
                    fw.emit_term(&format!("br i1 {flag}, label %{l_some}, label %{l_none}"));
                    fw.start_block(&l_none);
                    let z = emit_static_nullary_adt(mw, rt, *nullary_tag);
                    fw.emit(&format!("store ptr {}, ptr {slot}", z.repr));
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_some);
                    let payload = fw.fresh_reg("bpay");
                    fw.emit(&format!(
                        "{payload} = extractvalue {agg_name} {}, 1",
                        val.repr
                    ));
                    let pval = LlvmVal::new(*payload_ty, payload);
                    let bpay = emit_box_value(catalog, mw, rt, fw, &pval);
                    let obj =
                        rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, *payload_tag, &[bpay]);
                    fw.emit(&format!("store ptr {}, ptr {slot}", obj.repr));
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let out = fw.fresh_reg("bopt.r");
                    fw.emit(&format!("{out} = load ptr, ptr {slot}"));
                    LlvmVal::new(LlvmType::Ptr, out)
                }
                AggKind::TaggedUniform { ctor_arities } => {
                    let slot = fw.fresh_reg("badt.s");
                    fw.emit_alloca(&slot, "ptr");
                    fw.emit(&format!("store ptr null, ptr {slot}"));
                    let tag_reg = fw.fresh_reg("btag");
                    fw.emit(&format!(
                        "{tag_reg} = extractvalue {agg_name} {}, 0",
                        val.repr
                    ));
                    let l_end = fw.fresh_label("badt.end");
                    for (&ctor_tag, &arity) in ctor_arities {
                        let cmp = fw.fresh_reg("badt.c");
                        let l_hit = fw.fresh_label("badt.hit");
                        let l_nxt = fw.fresh_label("badt.nxt");
                        fw.emit(&format!("{cmp} = icmp eq i32 {tag_reg}, {ctor_tag}"));
                        fw.emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
                        fw.start_block(&l_hit);
                        let obj = if arity == 0 {
                            emit_static_nullary_adt(mw, rt, ctor_tag)
                        } else {
                            let mut boxed = Vec::with_capacity(arity);
                            for idx in 0..arity {
                                let fty = layout.fields[idx + 1];
                                let reg = fw.fresh_reg("bfld");
                                fw.emit(&format!(
                                    "{reg} = extractvalue {agg_name} {}, {}",
                                    val.repr,
                                    idx + 1
                                ));
                                boxed.push(emit_box_value(
                                    catalog,
                                    mw,
                                    rt,
                                    fw,
                                    &LlvmVal::new(fty, reg),
                                ));
                            }
                            rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, ctor_tag, &boxed)
                        };
                        fw.emit(&format!("store ptr {}, ptr {slot}", obj.repr));
                        fw.emit_term(&format!("br label %{l_end}"));
                        fw.start_block(&l_nxt);
                    }
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let out = fw.fresh_reg("badt.r");
                    fw.emit(&format!("{out} = load ptr, ptr {slot}"));
                    LlvmVal::new(LlvmType::Ptr, out)
                }
                AggKind::TaggedPacked { ctor_fields } => {
                    let slot = fw.fresh_reg("bpad.s");
                    fw.emit_alloca(&slot, "ptr");
                    fw.emit(&format!("store ptr null, ptr {slot}"));
                    let tag_reg = fw.fresh_reg("btag");
                    fw.emit(&format!(
                        "{tag_reg} = extractvalue {agg_name} {}, 0",
                        val.repr
                    ));
                    let l_end = fw.fresh_label("bpad.end");
                    for (&ctor_tag, ftys) in ctor_fields {
                        let cmp = fw.fresh_reg("bpad.c");
                        let l_hit = fw.fresh_label("bpad.hit");
                        let l_nxt = fw.fresh_label("bpad.nxt");
                        fw.emit(&format!("{cmp} = icmp eq i32 {tag_reg}, {ctor_tag}"));
                        fw.emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
                        fw.start_block(&l_hit);
                        let obj = if ftys.is_empty() {
                            emit_static_nullary_adt(mw, rt, ctor_tag)
                        } else {
                            let mut boxed = Vec::with_capacity(ftys.len());
                            for (idx, &fty) in ftys.iter().enumerate() {
                                let word = fw.fresh_reg("bword");
                                fw.emit(&format!(
                                    "{word} = extractvalue {agg_name} {}, {}",
                                    val.repr,
                                    idx + 1
                                ));
                                let unp = unpack_i64_to_scalar(fw, &word, fty);
                                boxed.push(emit_box_value(catalog, mw, rt, fw, &unp));
                            }
                            rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, ctor_tag, &boxed)
                        };
                        fw.emit(&format!("store ptr {}, ptr {slot}", obj.repr));
                        fw.emit_term(&format!("br label %{l_end}"));
                        fw.start_block(&l_nxt);
                    }
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let out = fw.fresh_reg("bpad.r");
                    fw.emit(&format!("{out} = load ptr, ptr {slot}"));
                    LlvmVal::new(LlvmType::Ptr, out)
                }
            }
        }
        LlvmType::I32 if val.repr == "0" => emit_static_boxed_unit(mw, rt),
        LlvmType::F32 => rt.emit_heap_aggregate(mw, fw, catalog, TAG_BOX, 1, slice::from_ref(val)),
        LlvmType::F64 => rt.emit_heap_aggregate(mw, fw, catalog, TAG_BOX, 2, slice::from_ref(val)),
        _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_BOX, 0, slice::from_ref(val)),
    }
}

/// Emits a zero-allocation `FLICK_FLAG_STATIC` boxed `i32 0` (`Unit`) cell.
pub(super) fn emit_static_boxed_unit(mw: &mut ModuleWriter, rt: &mut RuntimeEmitter) -> LlvmVal {
    rt.require_rc(mw);
    let sym = "__flick_boxed_unit";
    if mw.emitted_helpers.insert(sym.to_owned()) {
        let sz = rt.profile.header_bytes() + 8;
        let _ = writeln!(
            mw.globals,
            "@{sym} = internal constant {{ %flick_header, i32, i32 }} {{ %flick_header {{ i32 -1, i16 {TAG_BOX}, i16 1, i32 {sz}, i32 0, ptr null }}, i32 0, i32 0 }}"
        );
    }
    LlvmVal::new(LlvmType::Ptr, format!("@{sym}"))
}

pub(super) fn emit_static_nullary_adt(
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    tag: u32,
) -> LlvmVal {
    rt.require_rc(mw);
    let sym = format!("__flick_nullary_adt_{tag}");
    if mw.emitted_helpers.insert(sym.clone()) {
        let sz = if rt.profile.pointer_bits == 32 {
            24u32
        } else {
            32u32
        };
        let _ = writeln!(
            mw.globals,
            "@{sym} = internal constant {{ %flick_header, i32 }} {{ %flick_header {{ i32 -1, i16 {TAG_ADT}, i16 1, i32 {sz}, i32 0, ptr null }}, i32 {tag} }}"
        );
    }
    LlvmVal::new(LlvmType::Ptr, format!("@{sym}"))
}
