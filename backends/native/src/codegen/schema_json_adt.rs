//! Tagged-ADT JSON encoder emission for `flick/native`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::RuntimeEmitter;
use super::schema_json_enc::emit_json_enc_body;
use super::schema_plan::NativeAdtVariant;
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog, emit_extract_unboxed_field};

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
