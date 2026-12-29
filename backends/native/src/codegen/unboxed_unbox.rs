//! Uniform boundary unboxing adapter for unboxed aggregates (`#2534`).

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_retain_val;
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog};
use super::unboxed_emit::pack_scalar_to_i64;

#[expect(
    clippy::too_many_arguments,
    reason = "loads and unboxes one uniformly-boxed TAG_ADT slot"
)]
fn load_boxed_adt_field(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ptr_val: &LlvmVal,
    ptr_tys: &[LlvmType],
    idx: usize,
    target_ty: LlvmType,
) -> LlvmVal {
    let loaded = rt.emit_load_aggregate_field(fw, catalog, ptr_val, ptr_tys, idx);
    if target_ty == LlvmType::Ptr {
        emit_retain_val(catalog, mw, rt, fw, &loaded);
        loaded
    } else {
        emit_unbox_value(catalog, mw, rt, fw, &loaded, target_ty, false)
    }
}

/// Unboxes a heap `LlvmType::Ptr` into `target` (`Agg` or scalar) and releases the
/// heap box if `consume_ptr` is true.
#[expect(
    clippy::too_many_lines,
    reason = "handles Product, OptionTag, TaggedUniform, and TaggedPacked uniform field unboxing"
)]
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
                    if let Some(labels) = &layout.record_labels {
                        rt.require_dict(mw);
                        let mut cur = String::from("zeroinitializer");
                        for (idx, (label, &fty)) in labels.iter().zip(&layout.fields).enumerate() {
                            let mut bytes = label.as_bytes().to_vec();
                            bytes.push(0);
                            let kptr = mw.intern_utf8(&bytes).0;
                            let got = fw.fresh_reg("urec.f");
                            fw.emit(&format!(
                                "{got} = call ptr @flick_record_get_ptr(ptr {}, ptr {kptr}, i32 {idx})",
                                ptr_val.repr
                            ));
                            let got_val = LlvmVal::new(LlvmType::Ptr, got);
                            let fv = if fty == LlvmType::Ptr {
                                got_val
                            } else {
                                emit_unbox_value(catalog, mw, rt, fw, &got_val, fty, true)
                            };
                            let next = fw.fresh_reg("unb");
                            fw.emit(&format!(
                                "{next} = insertvalue {agg_name} {cur}, {} {}, {idx}",
                                fty.ir_name(),
                                fv.repr
                            ));
                            cur = next;
                        }
                        LlvmVal::new(target, cur)
                    } else {
                        let ptr_tys = vec![LlvmType::Ptr; layout.fields.len()];
                        let mut cur = String::from("zeroinitializer");
                        for (idx, &fty) in layout.fields.iter().enumerate() {
                            let fv = load_boxed_adt_field(
                                catalog, mw, rt, fw, ptr_val, &ptr_tys, idx, fty,
                            );
                            let next = fw.fresh_reg("unb");
                            fw.emit(&format!(
                                "{next} = insertvalue {agg_name} {cur}, {} {}, {idx}",
                                fty.ir_name(),
                                fv.repr
                            ));
                            cur = next;
                        }
                        LlvmVal::new(target, cur)
                    }
                }
                AggKind::OptionTag {
                    payload_tag,
                    payload_ty,
                    ..
                } => {
                    let tag = rt.emit_load_ctor_tag(fw, ptr_val);
                    let flag = fw.fresh_reg("uflag");
                    fw.emit(&format!("{flag} = icmp eq i32 {}, {payload_tag}", tag.repr));
                    let slot = fw.fresh_reg("uopt.s");
                    fw.emit_alloca(&slot, &agg_name);
                    fw.emit(&format!("store {agg_name} zeroinitializer, ptr {slot}"));
                    let l_some = fw.fresh_label("uopt.some");
                    let l_end = fw.fresh_label("uopt.end");
                    fw.emit_term(&format!("br i1 {flag}, label %{l_some}, label %{l_end}"));
                    fw.start_block(&l_some);
                    let fv = load_boxed_adt_field(
                        catalog,
                        mw,
                        rt,
                        fw,
                        ptr_val,
                        &[LlvmType::Ptr],
                        0,
                        *payload_ty,
                    );
                    let s0 = fw.fresh_reg("unb");
                    let s1 = fw.fresh_reg("unb");
                    fw.emit(&format!(
                        "{s0} = insertvalue {agg_name} zeroinitializer, i1 true, 0"
                    ));
                    fw.emit(&format!(
                        "{s1} = insertvalue {agg_name} {s0}, {} {}, 1",
                        payload_ty.ir_name(),
                        fv.repr
                    ));
                    fw.emit(&format!("store {agg_name} {s1}, ptr {slot}"));
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let res = fw.fresh_reg("uopt.r");
                    fw.emit(&format!("{res} = load {agg_name}, ptr {slot}"));
                    LlvmVal::new(target, res)
                }
                AggKind::TaggedUniform { ctor_arities } => {
                    let tag = rt.emit_load_ctor_tag(fw, ptr_val);
                    let slot = fw.fresh_reg("uadt.s");
                    fw.emit_alloca(&slot, &agg_name);
                    let init = fw.fresh_reg("unb");
                    fw.emit(&format!(
                        "{init} = insertvalue {agg_name} zeroinitializer, i32 {}, 0",
                        tag.repr
                    ));
                    fw.emit(&format!("store {agg_name} {init}, ptr {slot}"));
                    let l_end = fw.fresh_label("uadt.end");
                    for (&ctor_tag, &arity) in ctor_arities {
                        if arity == 0 {
                            continue;
                        }
                        let cmp = fw.fresh_reg("uadt.c");
                        let l_hit = fw.fresh_label("uadt.hit");
                        let l_nxt = fw.fresh_label("uadt.nxt");
                        fw.emit(&format!("{cmp} = icmp eq i32 {}, {ctor_tag}", tag.repr));
                        fw.emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
                        fw.start_block(&l_hit);
                        let ptr_tys = vec![LlvmType::Ptr; arity];
                        let mut cur = init.clone();
                        for idx in 0..arity {
                            let fty = layout.fields[idx + 1];
                            let fv = load_boxed_adt_field(
                                catalog, mw, rt, fw, ptr_val, &ptr_tys, idx, fty,
                            );
                            let next = fw.fresh_reg("unb");
                            fw.emit(&format!(
                                "{next} = insertvalue {agg_name} {cur}, {} {}, {}",
                                fty.ir_name(),
                                fv.repr,
                                idx + 1
                            ));
                            cur = next;
                        }
                        fw.emit(&format!("store {agg_name} {cur}, ptr {slot}"));
                        fw.emit_term(&format!("br label %{l_end}"));
                        fw.start_block(&l_nxt);
                    }
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let res = fw.fresh_reg("uadt.r");
                    fw.emit(&format!("{res} = load {agg_name}, ptr {slot}"));
                    LlvmVal::new(target, res)
                }
                AggKind::TaggedPacked { ctor_fields } => {
                    let tag = rt.emit_load_ctor_tag(fw, ptr_val);
                    let slot = fw.fresh_reg("upad.s");
                    fw.emit_alloca(&slot, &agg_name);
                    let init = fw.fresh_reg("unb");
                    fw.emit(&format!(
                        "{init} = insertvalue {agg_name} zeroinitializer, i32 {}, 0",
                        tag.repr
                    ));
                    fw.emit(&format!("store {agg_name} {init}, ptr {slot}"));
                    let l_end = fw.fresh_label("upad.end");
                    for (&ctor_tag, ftys) in ctor_fields {
                        if ftys.is_empty() {
                            continue;
                        }
                        let cmp = fw.fresh_reg("upad.c");
                        let l_hit = fw.fresh_label("upad.hit");
                        let l_nxt = fw.fresh_label("upad.nxt");
                        fw.emit(&format!("{cmp} = icmp eq i32 {}, {ctor_tag}", tag.repr));
                        fw.emit_term(&format!("br i1 {cmp}, label %{l_hit}, label %{l_nxt}"));
                        fw.start_block(&l_hit);
                        let ptr_tys = vec![LlvmType::Ptr; ftys.len()];
                        let mut cur = init.clone();
                        for (idx, &fty) in ftys.iter().enumerate() {
                            let fv = load_boxed_adt_field(
                                catalog, mw, rt, fw, ptr_val, &ptr_tys, idx, fty,
                            );
                            let word = pack_scalar_to_i64(fw, &fv);
                            let next = fw.fresh_reg("unb");
                            fw.emit(&format!(
                                "{next} = insertvalue {agg_name} {cur}, i64 {word}, {}",
                                idx + 1
                            ));
                            cur = next;
                        }
                        fw.emit(&format!("store {agg_name} {cur}, ptr {slot}"));
                        fw.emit_term(&format!("br label %{l_end}"));
                        fw.start_block(&l_nxt);
                    }
                    fw.emit_term(&format!("br label %{l_end}"));
                    fw.start_block(&l_end);
                    let res = fw.fresh_reg("upad.r");
                    fw.emit(&format!("{res} = load {agg_name}, ptr {slot}"));
                    LlvmVal::new(target, res)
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
