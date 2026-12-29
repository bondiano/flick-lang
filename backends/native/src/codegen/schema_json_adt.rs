//! Tagged-ADT JSON encoder and decoder emission for `flick/native`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::schema_json_dec::ensure_json_decoder_with;
use super::schema_json_enc::emit_json_enc_body;
use super::schema_plan::{NativeAdtVariant, NativeSchemaPlan};
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{
    AggKind, UnboxedCatalog, emit_construct_unboxed, emit_extract_unboxed_field, emit_unbox_value,
};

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
    rec_fns: &BTreeMap<String, String>,
) -> String {
    let tag_reg = if is_enum || val.ty == LlvmType::I32 {
        val.repr.clone()
    } else if let LlvmType::Agg(id) = val.ty {
        if matches!(catalog.get(id).kind, AggKind::Product) {
            "0".to_owned()
        } else {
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
        }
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
            let _ = emit_json_enc_body(catalog, mw, rt, fw, fp, &fv, jbuf, rec_fns);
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
    rec_fns: &BTreeMap<String, String>,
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
                .map(|(fp, _)| ensure_json_decoder_with(catalog, mw, rt, fp, rec_fns))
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

#[expect(
    clippy::too_many_arguments,
    reason = "result encoder handles Err/Ok JSON tags"
)]
pub(super) fn emit_json_enc_result(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    err: &NativeSchemaPlan,
    ok: &NativeSchemaPlan,
    err_ty: LlvmType,
    ok_ty: LlvmType,
    val: &LlvmVal,
    jbuf: &str,
    rec_fns: &BTreeMap<String, String>,
) -> String {
    let l_ok = fw.fresh_label("jres.ok");
    let l_err = fw.fresh_label("jres.err");
    let l_end = fw.fresh_label("jres.end");
    let ok_slot = fw.fresh_reg("jres.okp");
    fw.emit_alloca(&ok_slot, "i1");
    let is_ok = if let LlvmType::Agg(id) = val.ty {
        let t = fw.fresh_reg("jres.t");
        if matches!(catalog.get(id).kind, AggKind::OptionTag { .. }) {
            fw.emit(&format!(
                "{t} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            t
        } else {
            let cmp = fw.fresh_reg("jres.c");
            fw.emit(&format!(
                "{t} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            fw.emit(&format!("{cmp} = icmp eq i32 {t}, 1"));
            cmp
        }
    } else {
        let t = rt.emit_load_ctor_tag(fw, val);
        let c = fw.fresh_reg("jres.c");
        fw.emit(&format!("{c} = icmp eq i32 {}, 1", t.repr));
        c
    };
    fw.emit_term(&format!("br i1 {is_ok}, label %{l_ok}, label %{l_err}"));
    fw.start_block(&l_ok);
    push_ascii(mw, fw, jbuf, "{\"ok\":");
    let (ok_val, drop_ok_val) = if let LlvmType::Agg(id) = val.ty {
        (
            emit_extract_unboxed_field(catalog, fw, val, id, 1, 0),
            false,
        )
    } else {
        let raw = rt.emit_load_aggregate_field(fw, catalog, val, &[LlvmType::Ptr], 0);
        if ok_ty == LlvmType::Ptr {
            (raw, false)
        } else {
            (
                emit_unbox_value(catalog, mw, rt, fw, &raw, ok_ty, false),
                true,
            )
        }
    };
    let o_ok = emit_json_enc_body(catalog, mw, rt, fw, ok, &ok_val, jbuf, rec_fns);
    if drop_ok_val && catalog.is_managed(ok_val.ty) {
        emit_release_val(catalog, mw, rt, fw, &ok_val);
    }
    push_ascii(mw, fw, jbuf, "}");
    fw.emit(&format!("store i1 {o_ok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_err);
    push_ascii(mw, fw, jbuf, "{\"err\":");
    let (err_val, drop_err_val) = if let LlvmType::Agg(id) = val.ty {
        (
            emit_extract_unboxed_field(catalog, fw, val, id, 0, 0),
            false,
        )
    } else {
        let raw = rt.emit_load_aggregate_field(fw, catalog, val, &[LlvmType::Ptr], 0);
        if err_ty == LlvmType::Ptr {
            (raw, false)
        } else {
            (
                emit_unbox_value(catalog, mw, rt, fw, &raw, err_ty, false),
                true,
            )
        }
    };
    let e_ok = emit_json_enc_body(catalog, mw, rt, fw, err, &err_val, jbuf, rec_fns);
    if drop_err_val && catalog.is_managed(err_val.ty) {
        emit_release_val(catalog, mw, rt, fw, &err_val);
    }
    push_ascii(mw, fw, jbuf, "}");
    fw.emit(&format!("store i1 {e_ok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_end);
    let out = fw.fresh_reg("jres.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "handles both FLICK_TAG_DICT and FLICK_TAG_ADT heap records in JSON encoding"
)]
pub(super) fn emit_json_heap_rec_field(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    rec: &LlvmVal,
    label: &str,
    ftypes: &[LlvmType],
    idx: usize,
) -> (LlvmVal, bool) {
    rt.require_dict(mw);
    let fty = ftypes[idx];
    let is_d = fw.fresh_reg("jrec.isd");
    let cond = fw.fresh_reg("jrec.d");
    let l_dict = fw.fresh_label("jrec.dict");
    let l_adt = fw.fresh_label("jrec.adt");
    let l_done = fw.fresh_label("jrec.done");
    fw.emit(&format!(
        "{is_d} = call i32 @flick_struct_is_dict(ptr {})",
        rec.repr
    ));
    fw.emit(&format!("{cond} = icmp ne i32 {is_d}, 0"));
    fw.emit_term(&format!("br i1 {cond}, label %{l_dict}, label %{l_adt}"));

    fw.start_block(&l_dict);
    let mut bytes = label.as_bytes().to_vec();
    bytes.push(0);
    let kptr = mw.intern_utf8(&bytes).0;
    let raw = fw.fresh_reg("jrec.f");
    fw.emit(&format!(
        "{raw} = call ptr @flick_record_get_ptr(ptr {}, ptr {kptr}, i32 {idx})",
        rec.repr
    ));
    let dval = if fty == LlvmType::Ptr {
        LlvmVal::new(LlvmType::Ptr, raw)
    } else {
        emit_unbox_value(
            catalog,
            mw,
            rt,
            fw,
            &LlvmVal::new(LlvmType::Ptr, raw),
            fty,
            true,
        )
    };
    let l_dict_end = fw.current_block.clone();
    fw.emit_term(&format!("br label %{l_done}"));

    fw.start_block(&l_adt);
    let aval = rt.emit_load_aggregate_field(fw, catalog, rec, ftypes, idx);
    if catalog.is_managed(aval.ty) {
        super::ownership::emit_retain_val(catalog, mw, rt, fw, &aval);
    }
    let l_adt_end = fw.current_block.clone();
    fw.emit_term(&format!("br label %{l_done}"));

    fw.start_block(&l_done);
    let res = fw.fresh_reg("jrec.v");
    fw.emit(&format!(
        "{res} = phi {} [ {}, %{l_dict_end} ], [ {}, %{l_adt_end} ]",
        fty.ir_name(),
        dval.repr,
        aval.repr
    ));
    (LlvmVal::new(fty, res), true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "decodes {\"ok\":...} / {\"err\":...} Result JSON objects"
)]
pub(super) fn emit_json_dec_result(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    err: &NativeSchemaPlan,
    ok: &NativeSchemaPlan,
    err_ty: LlvmType,
    ok_ty: LlvmType,
    res_ty: LlvmType,
    doc: &str,
    node: &str,
    kind: &str,
    out: &str,
    rec_fns: &BTreeMap<String, String>,
) {
    let ok_fn = ensure_json_decoder_with(catalog, mw, rt, ok, rec_fns);
    let err_fn = ensure_json_decoder_with(catalog, mw, rt, err, rec_fns);
    let is_obj = fw.fresh_reg("jdr.k");
    let l_obj = fw.fresh_label("jdr.obj");
    let l_bad = fw.fresh_label("jdr.bad");
    fw.emit(&format!("{is_obj} = icmp eq i32 {kind}, 5"));
    fw.emit_term(&format!("br i1 {is_obj}, label %{l_obj}, label %{l_bad}"));
    fw.start_block(&l_obj);

    let (ok_g, ok_len) = mw.intern_utf8(b"ok");
    let ok_node = fw.fresh_reg("jdr.on");
    fw.emit(&format!(
        "{ok_node} = call i32 @flick_json_obj_find_ascii(ptr {doc}, i32 {node}, ptr {ok_g}, i32 {ok_len})"
    ));
    let has_ok = fw.fresh_reg("jdr.ho");
    let l_ok = fw.fresh_label("jdr.ok");
    let l_try_err = fw.fresh_label("jdr.te");
    fw.emit(&format!("{has_ok} = icmp sge i32 {ok_node}, 0"));
    fw.emit_term(&format!(
        "br i1 {has_ok}, label %{l_ok}, label %{l_try_err}"
    ));

    fw.start_block(&l_ok);
    let osl = fw.fresh_reg("jdr.os");
    fw.emit_alloca(&osl, &ok_ty.ir_name());
    let odec = fw.fresh_reg("jdr.od");
    let l_ok_s = fw.fresh_label("jdr.ok_s");
    fw.emit(&format!(
        "{odec} = call i1 @{ok_fn}(ptr {doc}, i32 {ok_node}, ptr {osl})"
    ));
    fw.emit_term(&format!("br i1 {odec}, label %{l_ok_s}, label %{l_bad}"));
    fw.start_block(&l_ok_s);
    let ov = fw.fresh_reg("jdr.ov");
    fw.emit(&format!("{ov} = load {}, ptr {osl}", ok_ty.ir_name()));
    let oval = LlvmVal::new(ok_ty, ov);
    let built_ok = if let LlvmType::Agg(id) = res_ty {
        emit_construct_unboxed(catalog, fw, id, 1, &[oval])
    } else {
        let bp = super::unboxed::emit_box_value(catalog, mw, rt, fw, &oval);
        rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 1, &[bp])
    };
    fw.emit(&format!(
        "store {} {}, ptr {out}",
        res_ty.ir_name(),
        built_ok.repr
    ));
    fw.emit_term("ret i1 true");

    fw.start_block(&l_try_err);
    let (err_g, err_len) = mw.intern_utf8(b"err");
    let err_node = fw.fresh_reg("jdr.en");
    fw.emit(&format!(
        "{err_node} = call i32 @flick_json_obj_find_ascii(ptr {doc}, i32 {node}, ptr {err_g}, i32 {err_len})"
    ));
    let has_err = fw.fresh_reg("jdr.he");
    let l_err = fw.fresh_label("jdr.err");
    fw.emit(&format!("{has_err} = icmp sge i32 {err_node}, 0"));
    fw.emit_term(&format!("br i1 {has_err}, label %{l_err}, label %{l_bad}"));

    fw.start_block(&l_err);
    let esl = fw.fresh_reg("jdr.es");
    fw.emit_alloca(&esl, &err_ty.ir_name());
    let edec = fw.fresh_reg("jdr.ed");
    let l_err_s = fw.fresh_label("jdr.err_s");
    fw.emit(&format!(
        "{edec} = call i1 @{err_fn}(ptr {doc}, i32 {err_node}, ptr {esl})"
    ));
    fw.emit_term(&format!("br i1 {edec}, label %{l_err_s}, label %{l_bad}"));
    fw.start_block(&l_err_s);
    let ev = fw.fresh_reg("jdr.ev");
    fw.emit(&format!("{ev} = load {}, ptr {esl}", err_ty.ir_name()));
    let eval = LlvmVal::new(err_ty, ev);
    let built_err = if let LlvmType::Agg(id) = res_ty {
        emit_construct_unboxed(catalog, fw, id, 0, &[eval])
    } else {
        let bp = super::unboxed::emit_box_value(catalog, mw, rt, fw, &eval);
        rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &[bp])
    };
    fw.emit(&format!(
        "store {} {}, ptr {out}",
        res_ty.ir_name(),
        built_err.repr
    ));
    fw.emit_term("ret i1 true");

    fw.start_block(&l_bad);
    fw.emit_term("ret i1 false");
}
