//! LLVM SSA emission and boundary boxing/unboxing adapters for unboxed aggregates (`#2534`).

use std::slice;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_retain_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT, TAG_BOX};
use super::types::{AggId, LlvmType};
use super::unboxed::{AggKind, UnboxedCatalog};

/// Constructs an unboxed SSA value of type `LlvmType::Agg(agg_id)` for constructor `ctor_tag`.
pub fn emit_construct_unboxed(
    catalog: &UnboxedCatalog,
    fw: &mut FuncWriter,
    agg_id: AggId,
    ctor_tag: u32,
    fields: &[LlvmVal],
) -> LlvmVal {
    let layout = catalog.get(agg_id);
    let agg_ty = LlvmType::Agg(agg_id);
    let agg_name = agg_ty.ir_name();
    let mut cur = String::from("zeroinitializer");

    match &layout.kind {
        AggKind::Product => {
            for (idx, val) in fields.iter().enumerate() {
                let next = fw.fresh_reg("agg");
                fw.emit(&format!(
                    "{next} = insertvalue {agg_name} {cur}, {} {}, {idx}",
                    val.ty.ir_name(),
                    val.repr
                ));
                cur = next;
            }
        }
        AggKind::OptionTag {
            nullary_tag,
            payload_tag,
            ..
        } => {
            if ctor_tag == *payload_tag {
                let with_tag = fw.fresh_reg("opt");
                fw.emit(&format!(
                    "{with_tag} = insertvalue {agg_name} zeroinitializer, i1 true, 0"
                ));
                cur = with_tag;
                if let Some(val) = fields.first() {
                    let with_val = fw.fresh_reg("opt");
                    fw.emit(&format!(
                        "{with_val} = insertvalue {agg_name} {cur}, {} {}, 1",
                        val.ty.ir_name(),
                        val.repr
                    ));
                    cur = with_val;
                }
            } else {
                debug_assert_eq!(ctor_tag, *nullary_tag);
            }
        }
        AggKind::TaggedUniform { .. } => {
            let with_tag = fw.fresh_reg("adt");
            fw.emit(&format!(
                "{with_tag} = insertvalue {agg_name} zeroinitializer, i32 {ctor_tag}, 0"
            ));
            cur = with_tag;
            for (idx, val) in fields.iter().enumerate() {
                let next = fw.fresh_reg("adt");
                fw.emit(&format!(
                    "{next} = insertvalue {agg_name} {cur}, {} {}, {}",
                    val.ty.ir_name(),
                    val.repr,
                    idx + 1
                ));
                cur = next;
            }
        }
        AggKind::TaggedPacked { .. } => {
            let with_tag = fw.fresh_reg("padt");
            fw.emit(&format!(
                "{with_tag} = insertvalue {agg_name} zeroinitializer, i32 {ctor_tag}, 0"
            ));
            cur = with_tag;
            for (idx, val) in fields.iter().enumerate() {
                let word = pack_scalar_to_i64(fw, val);
                let next = fw.fresh_reg("padt");
                fw.emit(&format!(
                    "{next} = insertvalue {agg_name} {cur}, i64 {word}, {}",
                    idx + 1
                ));
                cur = next;
            }
        }
    }
    LlvmVal::new(agg_ty, cur)
}

/// Emits an `i1` constructor tag test on an unboxed `LlvmType::Agg(agg_id)`.
pub fn emit_test_unboxed_tag(
    catalog: &UnboxedCatalog,
    fw: &mut FuncWriter,
    val: &LlvmVal,
    agg_id: AggId,
    ctor_tag: u32,
) -> LlvmVal {
    let layout = catalog.get(agg_id);
    let agg_name = LlvmType::Agg(agg_id).ir_name();
    match &layout.kind {
        AggKind::Product => LlvmVal::new(LlvmType::I1, "true"),
        AggKind::OptionTag { payload_tag, .. } => {
            let flag = fw.fresh_reg("otag");
            fw.emit(&format!("{flag} = extractvalue {agg_name} {}, 0", val.repr));
            if ctor_tag == *payload_tag {
                LlvmVal::new(LlvmType::I1, flag)
            } else {
                let neg = fw.fresh_reg("onone");
                fw.emit(&format!("{neg} = xor i1 {flag}, true"));
                LlvmVal::new(LlvmType::I1, neg)
            }
        }
        AggKind::TaggedUniform { .. } | AggKind::TaggedPacked { .. } => {
            let tag = fw.fresh_reg("utag");
            let cmp = fw.fresh_reg("ucmp");
            fw.emit(&format!("{tag} = extractvalue {agg_name} {}, 0", val.repr));
            fw.emit(&format!("{cmp} = icmp eq i32 {tag}, {ctor_tag}"));
            LlvmVal::new(LlvmType::I1, cmp)
        }
    }
}

/// Extracts one constructor/tuple/record field at `field_index` from an unboxed `Agg`.
pub fn emit_extract_unboxed_field(
    catalog: &UnboxedCatalog,
    fw: &mut FuncWriter,
    val: &LlvmVal,
    agg_id: AggId,
    ctor_tag: u32,
    field_index: usize,
) -> LlvmVal {
    let layout = catalog.get(agg_id);
    let agg_name = LlvmType::Agg(agg_id).ir_name();
    match &layout.kind {
        AggKind::Product => {
            let fty = layout.fields[field_index];
            let reg = fw.fresh_reg("ufld");
            fw.emit(&format!(
                "{reg} = extractvalue {agg_name} {}, {field_index}",
                val.repr
            ));
            LlvmVal::new(fty, reg)
        }
        AggKind::OptionTag { payload_ty, .. } => {
            let reg = fw.fresh_reg("ofld");
            fw.emit(&format!("{reg} = extractvalue {agg_name} {}, 1", val.repr));
            LlvmVal::new(*payload_ty, reg)
        }
        AggKind::TaggedUniform { .. } => {
            let fty = layout.fields[field_index + 1];
            let reg = fw.fresh_reg("ufld");
            fw.emit(&format!(
                "{reg} = extractvalue {agg_name} {}, {}",
                val.repr,
                field_index + 1
            ));
            LlvmVal::new(fty, reg)
        }
        AggKind::TaggedPacked { ctor_fields } => {
            let fty = ctor_fields
                .get(&ctor_tag)
                .and_then(|fs| fs.get(field_index))
                .copied()
                .unwrap_or(LlvmType::I32);
            let word = fw.fresh_reg("pword");
            fw.emit(&format!(
                "{word} = extractvalue {agg_name} {}, {}",
                val.repr,
                field_index + 1
            ));
            unpack_i64_to_scalar(fw, &word, fty)
        }
    }
}

/// Boxes an unboxed `LlvmType::Agg(agg_id)` (or scalar) into a heap `LlvmType::Ptr`
/// at a polymorphic or exported C-ABI boundary.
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
                    let fields: Vec<LlvmVal> = (0..layout.fields.len())
                        .map(|i| emit_extract_unboxed_field(catalog, fw, val, agg_id, 0, i))
                        .collect();
                    rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &fields)
                }
                AggKind::OptionTag {
                    nullary_tag,
                    payload_tag,
                    payload_ty,
                } => {
                    let flag = fw.fresh_reg("bflag");
                    let payload = fw.fresh_reg("bpay");
                    fw.emit(&format!("{flag} = extractvalue {agg_name} {}, 0", val.repr));
                    fw.emit(&format!(
                        "{payload} = extractvalue {agg_name} {}, 1",
                        val.repr
                    ));
                    let tag_reg = fw.fresh_reg("btag");
                    fw.emit(&format!(
                        "{tag_reg} = select i1 {flag}, i32 {payload_tag}, i32 {nullary_tag}"
                    ));
                    let pval = LlvmVal::new(*payload_ty, payload);
                    rt.emit_heap_aggregate_dynamic_tag(mw, fw, catalog, TAG_ADT, &tag_reg, &[pval])
                }
                AggKind::TaggedUniform { .. } | AggKind::TaggedPacked { .. } => {
                    let tag_reg = fw.fresh_reg("btag");
                    fw.emit(&format!(
                        "{tag_reg} = extractvalue {agg_name} {}, 0",
                        val.repr
                    ));
                    let mut fields = Vec::with_capacity(layout.fields.len().saturating_sub(1));
                    for (idx, &fty) in layout.fields.iter().enumerate().skip(1) {
                        let reg = fw.fresh_reg("bfld");
                        fw.emit(&format!(
                            "{reg} = extractvalue {agg_name} {}, {idx}",
                            val.repr
                        ));
                        fields.push(LlvmVal::new(fty, reg));
                    }
                    rt.emit_heap_aggregate_dynamic_tag(mw, fw, catalog, TAG_ADT, &tag_reg, &fields)
                }
            }
        }
        _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_BOX, 0, slice::from_ref(val)),
    }
}

/// Unboxes a heap `LlvmType::Ptr` into `target` (`Agg` or scalar) and releases the
/// heap box if `consume_ptr` is true.
pub fn emit_unbox_value(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ptr_val: &LlvmVal,
    target: LlvmType,
    consume_ptr: bool,
) -> LlvmVal {
    if target == LlvmType::Ptr {
        return ptr_val.clone();
    }
    let out = match target {
        LlvmType::Agg(agg_id) => {
            let layout = catalog.get(agg_id);
            let agg_name = target.ir_name();
            match &layout.kind {
                AggKind::Product => {
                    let mut cur = String::from("zeroinitializer");
                    for (idx, &fty) in layout.fields.iter().enumerate() {
                        let loaded =
                            rt.emit_load_aggregate_field(fw, catalog, ptr_val, &layout.fields, idx);
                        if catalog.is_managed(fty) {
                            emit_retain_val(catalog, mw, rt, fw, &loaded);
                        }
                        let next = fw.fresh_reg("unb");
                        fw.emit(&format!(
                            "{next} = insertvalue {agg_name} {cur}, {} {}, {idx}",
                            fty.ir_name(),
                            loaded.repr
                        ));
                        cur = next;
                    }
                    LlvmVal::new(target, cur)
                }
                AggKind::OptionTag {
                    payload_tag,
                    payload_ty,
                    ..
                } => {
                    let tag = rt.emit_load_ctor_tag(fw, ptr_val);
                    let flag = fw.fresh_reg("uflag");
                    fw.emit(&format!("{flag} = icmp eq i32 {}, {payload_tag}", tag.repr));
                    let loaded =
                        rt.emit_load_aggregate_field(fw, catalog, ptr_val, &[*payload_ty], 0);
                    if catalog.is_managed(*payload_ty) {
                        emit_retain_val(catalog, mw, rt, fw, &loaded);
                    }
                    let s0 = fw.fresh_reg("unb");
                    let s1 = fw.fresh_reg("unb");
                    fw.emit(&format!(
                        "{s0} = insertvalue {agg_name} zeroinitializer, i1 {flag}, 0"
                    ));
                    fw.emit(&format!(
                        "{s1} = insertvalue {agg_name} {s0}, {} {}, 1",
                        payload_ty.ir_name(),
                        loaded.repr
                    ));
                    LlvmVal::new(target, s1)
                }
                AggKind::TaggedUniform { .. } | AggKind::TaggedPacked { .. } => {
                    let tag = rt.emit_load_ctor_tag(fw, ptr_val);
                    let payload_tys = &layout.fields[1..];
                    let mut cur = fw.fresh_reg("unb");
                    fw.emit(&format!(
                        "{cur} = insertvalue {agg_name} zeroinitializer, i32 {}, 0",
                        tag.repr
                    ));
                    for (idx, &fty) in payload_tys.iter().enumerate() {
                        let loaded =
                            rt.emit_load_aggregate_field(fw, catalog, ptr_val, payload_tys, idx);
                        if catalog.is_managed(fty) {
                            emit_retain_val(catalog, mw, rt, fw, &loaded);
                        }
                        let next = fw.fresh_reg("unb");
                        fw.emit(&format!(
                            "{next} = insertvalue {agg_name} {cur}, {} {}, {}",
                            fty.ir_name(),
                            loaded.repr,
                            idx + 1
                        ));
                        cur = next;
                    }
                    LlvmVal::new(target, cur)
                }
            }
        }
        scalar => rt.emit_load_aggregate_field(fw, catalog, ptr_val, &[scalar], 0),
    };
    if consume_ptr {
        rt.require_rc(mw);
        fw.emit(&format!(
            "call void @flick_rc_release(ptr {})",
            ptr_val.repr
        ));
    }
    out
}

fn pack_scalar_to_i64(fw: &mut FuncWriter, val: &LlvmVal) -> String {
    match val.ty {
        LlvmType::I64 => val.repr.clone(),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let reg = fw.fresh_reg("zext64");
            fw.emit(&format!(
                "{reg} = zext {} {} to i64",
                val.ty.ir_name(),
                val.repr
            ));
            reg
        }
        LlvmType::F64 => {
            let reg = fw.fresh_reg("f64bits");
            fw.emit(&format!("{reg} = bitcast double {} to i64", val.repr));
            reg
        }
        LlvmType::F32 => {
            let i32_reg = fw.fresh_reg("f32bits");
            let i64_reg = fw.fresh_reg("f32ext");
            fw.emit(&format!("{i32_reg} = bitcast float {} to i32", val.repr));
            fw.emit(&format!("{i64_reg} = zext i32 {i32_reg} to i64"));
            i64_reg
        }
        LlvmType::Ptr | LlvmType::Agg(_) => "0".into(),
    }
}

fn unpack_i64_to_scalar(fw: &mut FuncWriter, word: &str, target: LlvmType) -> LlvmVal {
    match target {
        LlvmType::I64 => LlvmVal::new(LlvmType::I64, word),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let reg = fw.fresh_reg("truncs");
            fw.emit(&format!("{reg} = trunc i64 {word} to {}", target.ir_name()));
            LlvmVal::new(target, reg)
        }
        LlvmType::F64 => {
            let reg = fw.fresh_reg("bitsf64");
            fw.emit(&format!("{reg} = bitcast i64 {word} to double"));
            LlvmVal::new(LlvmType::F64, reg)
        }
        LlvmType::F32 => {
            let i32_reg = fw.fresh_reg("trunc32");
            let f32_reg = fw.fresh_reg("bitsf32");
            fw.emit(&format!("{i32_reg} = trunc i64 {word} to i32"));
            fw.emit(&format!("{f32_reg} = bitcast i32 {i32_reg} to float"));
            LlvmVal::new(LlvmType::F32, f32_reg)
        }
        other => LlvmVal::new(other, other.zero_lit()),
    }
}
