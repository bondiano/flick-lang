//! Tagged-ADT JSON encoder and decoder emission for `flick/native`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::schema_json_dec::ensure_json_decoder;
use super::schema_json_enc::emit_json_enc_body;
use super::schema_plan::NativeAdtVariant;
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog, emit_construct_unboxed, emit_extract_unboxed_field};

#[expect(
    clippy::too_many_arguments,
    reason = "ADT encoder emits tagged JSON switch"
)]
pub(super) fn emit_json_enc_adt(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    variants: &[NativeAdtVariant],
    is_enum: bool,
    val: &LlvmVal,
    jbuf: &str,
) -> String {
    let tag_reg = if is_enum || val.ty == LlvmType::I32 {
        val.repr.clone()
    } else if let LlvmType::Agg(id) = val.ty {
        let r = fw.fresh_reg("ja.t");
        if matches!(catalog.get(id).kind, AggKind::OptionTag { .. }) {
            let f = fw.fresh_reg("ja.f");
            fw.emit(&format!(
                "{f} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            fw.emit(&format!("{r} = zext i1 {f} to i32"));
        } else {
            fw.emit(&format!(
                "{r} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
        }
        r
    } else {
        rt.emit_load_ctor_tag(fw, val).repr
    };
    let l_def = fw.fresh_label("ja.def");
    let l_end = fw.fresh_label("ja.end");
    let ok_slot = fw.fresh_reg("ja.ok");
    fw.emit_alloca(&ok_slot, "i1");
    fw.emit(&format!("store i1 false, ptr {ok_slot}"));
    let mut arms = Vec::with_capacity(variants.len());
    let mut sw = format!("switch i32 {tag_reg}, label %{l_def} [");
    for v in variants {
        let lbl = fw.fresh_label("ja.v");
        let _ = write!(sw, " i32 {}, label %{lbl}", v.tag);
        arms.push((lbl, v));
    }
    sw.push_str(" ]");
    fw.emit_term(&sw);
    for (lbl, v) in arms {
        fw.start_block(&lbl);
        push_ascii(mw, fw, jbuf, &format!("{{\"_tag\":\"{}\"", v.name));
        let ftypes: Vec<LlvmType> = v.fields.iter().map(|(_, t)| *t).collect();
        for (fi, (fp, _)) in v.fields.iter().enumerate() {
            push_ascii(mw, fw, jbuf, &format!(",\"_{fi}\":"));
            let fv = match val.ty {
                LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, v.tag, fi),
                _ => rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, fi),
            };
            let _ = emit_json_enc_body(catalog, mw, rt, fw, fp, &fv, jbuf);
        }
        push_ascii(mw, fw, jbuf, "}");
        fw.emit(&format!("store i1 true, ptr {ok_slot}"));
        fw.emit_term(&format!("br label %{l_end}"));
    }
    fw.start_block(&l_def);
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_end);
    let out = fw.fresh_reg("ja.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits tagged-ADT flat-arena JSON decoder matching {\"_tag\":...,\"_0\":...}"
)]
pub(super) fn emit_json_dec_adt(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    variants: &[NativeAdtVariant],
    adt_ty: LlvmType,
    is_enum: bool,
    doc: &str,
    node: &str,
    kind: &str,
    out: &str,
) {
    let is_obj = fw.fresh_reg("jda.k");
    let l_obj = fw.fresh_label("jda.obj");
    let l_bad = fw.fresh_label("jda.bad");
    fw.emit(&format!("{is_obj} = icmp eq i32 {kind}, 5"));
    fw.emit_term(&format!("br i1 {is_obj}, label %{l_obj}, label %{l_bad}"));
    fw.start_block(&l_obj);

    let (tag_key_g, tag_key_len) = mw.intern_utf8(b"_tag");
    let tag_node = fw.fresh_reg("jda.tn");
    fw.emit(&format!(
        "{tag_node} = call i32 @flick_json_obj_find_ascii(ptr {doc}, i32 {node}, ptr {tag_key_g}, i32 {tag_key_len})"
    ));
    let has_tag = fw.fresh_reg("jda.ht");
    let l_chk = fw.fresh_label("jda.chk");
    fw.emit(&format!("{has_tag} = icmp sge i32 {tag_node}, 0"));
    fw.emit_term(&format!("br i1 {has_tag}, label %{l_chk}, label %{l_bad}"));
    fw.start_block(&l_chk);

    let mut dec_fns: Vec<Vec<String>> = Vec::with_capacity(variants.len());
    for v in variants {
        dec_fns.push(
            v.fields
                .iter()
                .map(|(fp, _)| ensure_json_decoder(catalog, mw, rt, fp))
                .collect(),
        );
    }

    for (vi, (v, fns)) in variants.iter().zip(&dec_fns).enumerate() {
        let (ng, nlen) = mw.intern_utf8(v.name.as_bytes());
        let eq = fw.fresh_reg(&format!("jda.eq{vi}"));
        let l_hit = fw.fresh_label(&format!("jda.h{vi}"));
        let l_miss = fw.fresh_label(&format!("jda.m{vi}"));
        fw.emit(&format!(
            "{eq} = call i1 @flick_json_key_eq_ascii(ptr {doc}, i32 {tag_node}, ptr {ng}, i32 {nlen})"
        ));
        fw.emit_term(&format!("br i1 {eq}, label %{l_hit}, label %{l_miss}"));
        fw.start_block(&l_hit);

        let mut vals = Vec::with_capacity(v.fields.len());
        for (fi, ((_, fty), dfn)) in v.fields.iter().zip(fns).enumerate() {
            let key = format!("_{fi}");
            let (kg, klen) = mw.intern_utf8(key.as_bytes());
            let fnode = fw.fresh_reg(&format!("jda.fn{vi}_{fi}"));
            fw.emit(&format!(
                "{fnode} = call i32 @flick_json_obj_find_ascii(ptr {doc}, i32 {node}, ptr {kg}, i32 {klen})"
            ));
            let has_f = fw.fresh_reg(&format!("jda.hf{vi}_{fi}"));
            let l_dec = fw.fresh_label(&format!("jda.df{vi}_{fi}"));
            let l_ab = fw.fresh_label(&format!("jda.ab{vi}_{fi}"));
            fw.emit(&format!("{has_f} = icmp sge i32 {fnode}, 0"));
            fw.emit_term(&format!("br i1 {has_f}, label %{l_dec}, label %{l_ab}"));
            fw.start_block(&l_dec);
            let sl = fw.fresh_reg(&format!("jda.sl{vi}_{fi}"));
            fw.emit_alloca(&sl, &fty.ir_name());
            let ok = fw.fresh_reg(&format!("jda.ok{vi}_{fi}"));
            let l_nx = fw.fresh_label(&format!("jda.nx{vi}_{fi}"));
            fw.emit(&format!(
                "{ok} = call i1 @{dfn}(ptr {doc}, i32 {fnode}, ptr {sl})"
            ));
            fw.emit_term(&format!("br i1 {ok}, label %{l_nx}, label %{l_ab}"));
            fw.start_block(&l_ab);
            for prev in &vals {
                emit_release_val(catalog, mw, rt, fw, prev);
            }
            fw.emit_term("ret i1 false");
            fw.start_block(&l_nx);
            let lv = fw.fresh_reg(&format!("jda.lv{vi}_{fi}"));
            fw.emit(&format!("{lv} = load {}, ptr {sl}", fty.ir_name()));
            vals.push(LlvmVal::new(*fty, lv));
        }

        let built = if is_enum || adt_ty == LlvmType::I32 {
            LlvmVal::new(LlvmType::I32, v.tag.to_string())
        } else if let LlvmType::Agg(id) = adt_ty {
            emit_construct_unboxed(catalog, fw, id, v.tag, &vals)
        } else {
            rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, v.tag, &vals)
        };
        fw.emit(&format!(
            "store {} {}, ptr {out}",
            adt_ty.ir_name(),
            built.repr
        ));
        fw.emit_term("ret i1 true");

        fw.start_block(&l_miss);
    }
    fw.emit_term("ret i1 false");
    fw.start_block(&l_bad);
    fw.emit_term("ret i1 false");
}
